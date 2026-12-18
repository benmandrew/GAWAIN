//! The client of the Spot fork servers (`tools/spot-forkserver.cpp`), which
//! run a Spot tool in a forked child per call and so skip its start-up.
//!
//! [`process::run`](super::process::run) tries [`run`] first. A tool is
//! served when `<tool>-forkserver` sits beside the `<tool>` that an exec
//! would start, so both come from one Spot build; `flake.nix` puts them
//! there. Every other call is an exec, as on a host with no server.
//!
//! Servers are kept in a pool, one per tool and concurrent caller, and last
//! until this process exits, when the kernel closes their stdin. The limits
//! hold per call: the child sets the memory and CPU limits on itself, and
//! at the timeout, or at the cutoff of the run, the client kills the
//! server's process group, tool included. A server that fails in any other
//! way is killed, the call runs as an exec in the time left, and no server
//! is used again. See "Spot fork
//! server" in `docs/dev/oracle-performance.md`.

use std::ffi::OsStr;
use std::io::{self, Read, Write};
use std::os::fd::AsRawFd;
use std::os::unix::process::{CommandExt, ExitStatusExt};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, ExitStatus, Stdio};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Mutex;
use std::time::{Duration, Instant};

use super::process::{self, Limits, Output, RunError};

/// The idle servers, each with the path of its binary.
static IDLE: Mutex<Vec<(PathBuf, Server)>> = Mutex::new(Vec::new());

/// Set once a server has failed, after which every call is an exec.
static FAILED: AtomicBool = AtomicBool::new(false);

/// Runs `command` on a fork server until `end`, which a timeout error
/// means it ran past, or returns `None` if the caller must exec it.
pub(super) fn run(
    command: &Command,
    stdin: &str,
    limits: Limits,
    end: Instant,
) -> Option<Result<Output, RunError>> {
    // A server has this process's environment and directory.
    let plain = command.get_envs().len() == 0 && command.get_current_dir().is_none();
    if !plain || FAILED.load(Ordering::Relaxed) {
        return None;
    }
    let path = std::env::var_os("PATH").unwrap_or_default();
    let binary = server_for(command.get_program(), &path)?;
    match serve(&binary, &request(command, stdin, limits), end) {
        Ok(output) => Some(output),
        Err(error) if error.kind() == io::ErrorKind::TimedOut => {
            Some(Err(RunError::TimedOut(limits.timeout)))
        }
        Err(error) => {
            if !FAILED.swap(true, Ordering::Relaxed) {
                eprintln!("{}: {error}; using execs instead", binary.display());
            }
            None
        }
    }
}

/// The fork server beside the `program` that an exec would find on `path`.
fn server_for(program: &OsStr, path: &OsStr) -> Option<PathBuf> {
    let tool = std::env::split_paths(path)
        .map(|dir| dir.join(program))
        .find(|tool| tool.is_file())?;
    let mut server = tool.into_os_string();
    server.push("-forkserver");
    Some(PathBuf::from(server)).filter(|server| server.is_file())
}

/// The request in the protocol of `tools/spot-forkserver.cpp`.
fn request(command: &Command, stdin: &str, limits: Limits) -> Vec<u8> {
    let mut args = Vec::new();
    for arg in std::iter::once(command.get_program()).chain(command.get_args()) {
        args.extend_from_slice(arg.as_encoded_bytes());
        args.push(0);
    }
    let sizes = [args.len() as u64, stdin.len() as u64];
    let bounds = [limits.memory_bytes, limits.cpu_secs()];
    let mut request = Vec::new();
    for field in sizes.into_iter().chain(bounds) {
        request.extend_from_slice(&field.to_ne_bytes());
    }
    request.extend_from_slice(&args);
    request.extend_from_slice(stdin.as_bytes());
    request
}

/// Sends `request` to an idle or new server of `binary`. An error drops the
/// server, which kills it.
fn serve(binary: &Path, request: &[u8], deadline: Instant) -> io::Result<Result<Output, RunError>> {
    let idle = {
        let mut pool = IDLE.lock().expect("no panic holds the pool");
        let found = pool.iter().position(|(path, _)| path == binary);
        found.map(|i| pool.swap_remove(i).1)
    };
    let mut server = match idle {
        Some(server) => {
            process::list(server.group());
            server
        }
        None => Server::start(binary)?,
    };
    let output = server.ask(request, deadline);
    process::unlist(server.group());
    let output = output?;
    let mut pool = IDLE.lock().expect("no panic holds the pool");
    pool.push((binary.to_owned(), server));
    Ok(output)
}

/// One fork server, the leader of its own session.
struct Server {
    child: Child,
    stdin: ChildStdin,
    stdout: ChildStdout,
}

impl Server {
    /// A new server, with its group on the list of [`process::spawn_listed`].
    fn start(binary: &Path) -> io::Result<Server> {
        let mut command = Command::new(binary);
        // SAFETY: setsid and pthread_sigmask are async-signal-safe.
        unsafe {
            command.pre_exec(|| {
                if libc::setsid() < 0 {
                    return Err(io::Error::last_os_error());
                }
                // The tools inherit the mask, which `on_sigterm` changes.
                process::set_sigterm(libc::SIG_UNBLOCK);
                Ok(())
            });
        }
        command.stdin(Stdio::piped()).stdout(Stdio::piped());
        let mut child = process::spawn_listed(&mut command)?;
        Ok(Server {
            stdin: child.stdin.take().expect("stdin is piped"),
            stdout: child.stdout.take().expect("stdout is piped"),
            child,
        })
    }

    fn group(&self) -> libc::pid_t {
        self.child.id() as libc::pid_t
    }

    /// The answer to `request`, or an error of kind `TimedOut` at
    /// `deadline`, or another for a broken server. After an error the server
    /// is out of step and must be dropped.
    fn ask(&mut self, request: &[u8], deadline: Instant) -> io::Result<Result<Output, RunError>> {
        // The server reads the whole request before it runs the tool, so
        // this write cannot wait on the tool.
        self.stdin.write_all(request)?;
        let header = self.read(24, deadline)?;
        let field = |i: usize| {
            let bytes = header[8 * i..8 * (i + 1)].try_into();
            u64::from_ne_bytes(bytes.expect("8 bytes"))
        };
        // The status of a wait fits an i32.
        let status = ExitStatus::from_raw(field(0) as i32);
        let stdout = self.read(field(1) as usize, deadline)?;
        let stderr = self.read(field(2) as usize, deadline)?;
        Ok(match status.signal() {
            Some(signal) => Err(RunError::Signalled(signal)),
            None => Ok(Output {
                status,
                stdout: String::from_utf8_lossy(&stdout).into_owned(),
                stderr: String::from_utf8_lossy(&stderr).into_owned(),
            }),
        })
    }

    /// Exactly `size` bytes of the server's stdout.
    fn read(&mut self, size: usize, deadline: Instant) -> io::Result<Vec<u8>> {
        let mut bytes = vec![0; size];
        let mut filled = 0;
        while filled < size {
            let left = deadline.saturating_duration_since(Instant::now());
            // Rounded up, so the poll does not wake before the deadline.
            let millis = (left + Duration::from_micros(999)).as_millis();
            let mut watch = libc::pollfd {
                fd: self.stdout.as_raw_fd(),
                events: libc::POLLIN,
                revents: 0,
            };
            let millis = libc::c_int::try_from(millis).unwrap_or(libc::c_int::MAX);
            // SAFETY: `watch` is one valid pollfd for the whole call.
            match unsafe { libc::poll(&mut watch, 1, millis) } {
                0 => return Err(io::ErrorKind::TimedOut.into()),
                -1 => match io::Error::last_os_error() {
                    e if e.kind() == io::ErrorKind::Interrupted => continue,
                    e => return Err(e),
                },
                _ => match self.stdout.read(&mut bytes[filled..])? {
                    0 => return Err(io::ErrorKind::UnexpectedEof.into()),
                    n => filled += n,
                },
            }
        }
        Ok(bytes)
    }
}

impl Drop for Server {
    /// Kills the server and the tool it may be running.
    fn drop(&mut self) {
        // SAFETY: killpg has no memory-safety preconditions. The server is
        // not reaped yet, so its pid, which is its group's id, is still its.
        unsafe {
            libc::killpg(self.group(), libc::SIGKILL);
        }
        let _ = self.child.wait();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const LIMITS: Limits = Limits {
        timeout: Duration::from_secs(60),
        memory_bytes: 4 << 30,
    };

    /// `ltl2tgba -D` needs an automaton of 2^24 states for this, so it runs
    /// until a limit stops it.
    const HARD: &str = "F(a & X X X X X X X X X X X X X X X X X X X X X X X X b)\n";

    /// True when `tool` has a fork server; otherwise prints why `test` skips.
    fn have_server(tool: &str, test: &str) -> bool {
        let path = std::env::var_os("PATH").unwrap_or_default();
        let found = server_for(OsStr::new(tool), &path).is_some();
        if !found {
            eprintln!("skipping {test}: no {tool}-forkserver beside {tool}");
        }
        found
    }

    fn served(tool: &str, args: &[&str], stdin: &str, limits: Limits) -> Result<Output, RunError> {
        let end = Instant::now() + limits.timeout;
        run(Command::new(tool).args(args), stdin, limits, end)
            .unwrap_or_else(|| panic!("the server did not serve {tool} {args:?}"))
    }

    fn exec(tool: &str, args: &[&str], stdin: &str) -> std::process::Output {
        let mut child = Command::new(tool)
            .args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        let mut pipe = child.stdin.take().unwrap();
        let text = stdin.to_owned();
        let writer = std::thread::spawn(move || drop(pipe.write_all(text.as_bytes())));
        let output = child.wait_with_output().unwrap();
        writer.join().unwrap();
        output
    }

    /// The tool's arguments and its stdin, for each call in
    /// `tests/data/spot_calls.txt`: a line `# tool args`, then the stdin.
    fn corpus() -> Vec<(Vec<&'static str>, &'static str)> {
        include_str!("../../tests/data/spot_calls.txt")
            .split("# ")
            .skip(1)
            .map(|call| {
                let (line, stdin) = call.split_once('\n').unwrap();
                (line.split(' ').collect(), stdin)
            })
            .collect()
    }

    #[test]
    fn a_server_answers_real_calls_as_an_exec_does() {
        let test = "a_server_answers_real_calls_as_an_exec_does";
        if !["ltlfilt", "ltl2tgba", "ltlf2dfa"]
            .iter()
            .all(|tool| have_server(tool, test))
        {
            return;
        }
        // The last two print to stderr and exit with status 2.
        let mut calls = corpus();
        calls.push((vec!["ltl2tgba", "-D", "-H", "-F", "-"], "a U\n"));
        calls.push((vec!["ltlfilt", "--no-such-option"], ""));
        for (call, stdin) in calls {
            let (tool, args) = call.split_first().unwrap();
            let expected = exec(tool, args, stdin);
            let output = served(tool, args, stdin, LIMITS).unwrap();
            assert_eq!(output.status, expected.status, "{call:?} on {stdin}");
            assert_eq!(output.stdout.as_bytes(), expected.stdout, "{call:?}");
            assert_eq!(output.stderr.as_bytes(), expected.stderr, "{call:?}");
        }
    }

    #[test]
    fn a_served_call_is_killed_at_its_timeout() {
        if !have_server("ltl2tgba", "a_served_call_is_killed_at_its_timeout") {
            return;
        }
        let timeout = Duration::from_millis(300);
        let limits = Limits { timeout, ..LIMITS };
        let start = Instant::now();
        let error = served("ltl2tgba", &["-D", "-F", "-"], HARD, limits).unwrap_err();
        assert!(matches!(error, RunError::TimedOut(t) if t == timeout));
        assert!(start.elapsed() < Duration::from_secs(3));
        let output = served("ltl2tgba", &["-D", "-F", "-"], "a\n", LIMITS).unwrap();
        assert!(output.status.success());
    }

    #[test]
    fn the_memory_limit_holds_for_one_call_only() {
        if !have_server("ltl2tgba", "the_memory_limit_holds_for_one_call_only") {
            return;
        }
        let limits = Limits {
            memory_bytes: 256 << 20,
            ..LIMITS
        };
        match served("ltl2tgba", &["-D", "-F", "-"], HARD, limits) {
            Ok(output) => assert!(!output.status.success(), "{output:?}"),
            Err(error) => assert!(matches!(error, RunError::Signalled(_)), "{error}"),
        }
        let output = served("ltl2tgba", &["-D", "-F", "-"], "a\n", LIMITS).unwrap();
        assert!(output.status.success());
    }

    /// The kernel closes a dead client's end of the server's stdin.
    #[test]
    #[cfg(target_os = "linux")]
    fn no_tool_outlives_its_client() {
        if !have_server("ltl2tgba", "no_tool_outlives_its_client") {
            return;
        }
        let path = std::env::var_os("PATH").unwrap();
        let binary = server_for(OsStr::new("ltl2tgba"), &path).unwrap();
        let mut command = Command::new("ltl2tgba");
        let request = request(command.args(["-D", "-F", "-"]), HARD, LIMITS);
        let mut child = Command::new(binary)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        let mut stdin = child.stdin.take().unwrap();
        stdin.write_all(&request).unwrap();

        let children = format!("/proc/{0}/task/{0}/children", child.id());
        let deadline = Instant::now() + Duration::from_secs(10);
        let tool = loop {
            let pids = std::fs::read_to_string(&children).unwrap();
            if let Some(pid) = pids.split_whitespace().next() {
                break pid.to_owned();
            }
            assert!(Instant::now() < deadline, "the server started no tool");
            std::thread::sleep(Duration::from_millis(5));
        };
        drop(stdin);
        child.wait().unwrap();
        // The orphan is reaped by its new parent; a zombie counts as dead.
        while std::fs::read_to_string(format!("/proc/{tool}/stat"))
            .is_ok_and(|stat| !stat.contains(") Z "))
        {
            assert!(Instant::now() < deadline, "tool {tool} is alive");
            std::thread::sleep(Duration::from_millis(5));
        }
    }
}
