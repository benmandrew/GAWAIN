// A fork server for one of Spot's command-line tools: it runs the tool's own
// `main` in a forked child per request, so a request skips the exec and the
// tool's start-up, most of which is building BuDDy's node table. The design
// and its measurements are in "Spot fork server" in
// docs/dev/oracle-performance.md. src/oracle/forkserver.rs is the client.
//
// flake.nix links this file with one tool's object file, under
// `-Wl,--wrap=main`, so that the program starts in `__wrap_main` below and
// the tool's `main` is `__real_main`. One binary per tool means that no two
// tools' symbols meet.
//
// Protocol, on stdin and stdout, in native byte order:
//   request  Request, then `args` bytes of argv (argv[0] included, each
//            argument ending in a NUL), then `input` bytes of stdin;
//   reply    Reply, then the tool's stdout, then its stderr.
// The server serves one request at a time and exits at end of input. A
// client that gives up on a request kills the server's process group, which
// holds the tool too. On any internal failure the server exits without a
// reply, and the client runs the tool itself.
//
// The server allocates no heap memory after start-up, so every child starts
// from the same heap and an answer cannot depend on earlier requests.
//
// No tool outlives its client. The server polls stdin while a tool runs, and
// the kernel closes that pipe however the client dies. The server then exits,
// and the tool dies with it through PR_SET_PDEATHSIG.

#include <poll.h>
#include <signal.h>
#include <sys/mman.h>
#include <sys/prctl.h>
#include <sys/resource.h>
#include <sys/sendfile.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <unistd.h>

#include <cerrno>
#include <cstdint>
#include <cstdlib>

#include <spot/twa/bdddict.hh>

extern "C" int __real_main(int, char**);

namespace {

struct Request {
    std::uint64_t args;
    std::uint64_t input;
    std::uint64_t memory_bytes;  // RLIMIT_AS
    std::uint64_t cpu_secs;      // RLIMIT_CPU
};

struct Reply {
    std::int64_t status;  // as wait4 gives it
    std::uint64_t out;
    std::uint64_t err;
};

char g_args[4096];
char* g_argv[sizeof g_args + 1];
char g_buffer[1 << 16];

void check(bool ok) {
    if (!ok) _exit(1);
}

// Reads exactly `size` bytes of stdin; false at end of input.
bool read_all(void* data, std::size_t size) {
    for (char* at = static_cast<char*>(data); size > 0;) {
        const ssize_t got = read(STDIN_FILENO, at, size);
        if (got < 0 && errno == EINTR) continue;
        if (got <= 0) return false;
        at += got;
        size -= static_cast<std::size_t>(got);
    }
    return true;
}

void write_all(int fd, const void* data, std::size_t size) {
    for (const char* at = static_cast<const char*>(data); size > 0;) {
        const ssize_t put = write(fd, at, size);
        if (put < 0 && errno == EINTR) continue;
        check(put > 0);
        at += put;
        size -= static_cast<std::size_t>(put);
    }
}

int memory_file() {
    const int fd = memfd_create("spot-forkserver", MFD_CLOEXEC);
    check(fd >= 0);
    return fd;
}

[[noreturn]] void run_tool(const Request& request, int in, int out, int err,
                           pid_t server) {
    check(prctl(PR_SET_PDEATHSIG, SIGKILL) == 0 && getppid() == server);
    const rlimit memory{request.memory_bytes, request.memory_bytes};
    const rlimit cpu{request.cpu_secs, request.cpu_secs};
    check(setrlimit(RLIMIT_AS, &memory) == 0 &&
          setrlimit(RLIMIT_CPU, &cpu) == 0);
    check(dup2(in, STDIN_FILENO) >= 0 && dup2(out, STDOUT_FILENO) >= 0 &&
          dup2(err, STDERR_FILENO) >= 0);
    int argc = 0;
    for (std::size_t i = 0; i < request.args; ++i) {
        if (i == 0 || g_args[i - 1] == '\0') g_argv[argc++] = g_args + i;
    }
    // exit, not _exit: it flushes stdout, as returning from main would.
    std::exit(__real_main(argc, g_argv));
}

// Waits for the tool. A client that hangs up meanwhile ends the server.
int wait_for(pid_t tool) {
    const int fd = static_cast<int>(syscall(SYS_pidfd_open, tool, 0));
    check(fd >= 0);
    pollfd watch[2] = {{fd, POLLIN, 0}, {STDIN_FILENO, 0, 0}};
    while (poll(watch, 2, -1) < 0) check(errno == EINTR);
    check(watch[1].revents == 0);
    close(fd);
    int status = 0;
    while (waitpid(tool, &status, 0) < 0) check(errno == EINTR);
    return status;
}

void send_file(int fd, std::uint64_t size) {
    for (off_t at = 0; static_cast<std::uint64_t>(at) < size;) {
        check(sendfile(STDOUT_FILENO, fd, &at, size - at) > 0 ||
              errno == EINTR);
    }
}

void serve(const Request& request) {
    check(request.args > 0 && request.args <= sizeof g_args &&
          read_all(g_args, request.args));
    const int in = memory_file(), out = memory_file(), err = memory_file();
    for (std::uint64_t left = request.input; left > 0;) {
        const std::size_t size = left < sizeof g_buffer ? left : sizeof g_buffer;
        check(read_all(g_buffer, size));
        write_all(in, g_buffer, size);
        left -= size;
    }
    check(lseek(in, 0, SEEK_SET) == 0);

    const pid_t server = getpid();
    const pid_t tool = fork();
    check(tool >= 0);
    if (tool == 0) run_tool(request, in, out, err, server);
    Reply reply{wait_for(tool), 0, 0};
    reply.out = static_cast<std::uint64_t>(lseek(out, 0, SEEK_END));
    reply.err = static_cast<std::uint64_t>(lseek(err, 0, SEEK_END));
    write_all(STDOUT_FILENO, &reply, sizeof reply);
    send_file(out, reply.out);
    send_file(err, reply.err);
    close(in);
    close(out);
    close(err);
}

}  // namespace

extern "C" int __wrap_main(int, char**) {
    // The first dictionary starts BuDDy with Spot's own settings, and every
    // child inherits the table. It is never freed, so that a tool's exit
    // runs only the tool's own destructors.
    new spot::bdd_dict_ptr(spot::make_bdd_dict());
    Request request;
    while (read_all(&request, sizeof request)) serve(request);
    return 0;
}
