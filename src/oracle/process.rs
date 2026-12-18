//! The one place the crate spawns external tools.
//!
//! [`run`] starts a command in its own session, with a memory and a CPU-time
//! limit and (on Linux) a parent-death signal, feeds it stdin, and captures
//! stdout and stderr. On a timeout it kills the child's whole process group,
//! since tools such as `pan` and `gcc` start children of their own. A
//! timeout or a death by signal is a [`RunError`], which a back end reports
//! as `Verdict::Unknown`, never as a verdict. [`on_sigterm`] lets a program
//! end on SIGTERM with its children killed and its counters written, and
//! [`set_cutoff`] gives every call one time to be over by. See "Persistent processes,
//! parallelism and resource limits" in `docs/dev/oracle-performance.md`.

use std::fmt;
use std::io::{self, Read, Write};
use std::os::unix::process::{CommandExt, ExitStatusExt};
use std::process::{Child, Command, ExitStatus, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Mutex;
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

use super::forkserver;

/// Resource limits for one child.
#[derive(Clone, Copy, Debug)]
pub struct Limits {
    /// Wall-clock time before the process group is killed.
    pub timeout: Duration,
    /// The memory cap in bytes. On Linux it is `RLIMIT_AS`, which caps
    /// virtual memory, not resident memory, so leave headroom over the
    /// resident size the tool is expected to reach. macOS rejects any
    /// `RLIMIT_AS` below the address space a process maps at start, so there
    /// [`run`] polls the physical footprint of the child's process group and
    /// kills the group with `SIGKILL` once the sum exceeds this.
    pub memory_bytes: u64,
}

impl Limits {
    /// `RLIMIT_CPU` for the child. It has whole-second resolution; the
    /// wall-clock timeout is the real bound and the CPU limit only a
    /// backstop if this process dies.
    pub(super) fn cpu_secs(self) -> u64 {
        self.timeout.as_secs() + 1
    }
}

/// What a child that exited by itself wrote.
#[derive(Debug)]
pub struct Output {
    /// The exit status. It is never a death by signal.
    pub status: ExitStatus,
    /// Standard output, lossily decoded as UTF-8.
    pub stdout: String,
    /// Standard error, lossily decoded as UTF-8.
    pub stderr: String,
}

/// Why a run gave no output.
#[derive(Debug)]
pub enum RunError {
    /// The command could not be started.
    Spawn(io::Error),
    /// The child ran past [`Limits::timeout`] and its group was killed.
    TimedOut(Duration),
    /// The child died of this signal, for example `SIGXCPU` from the CPU
    /// limit or `SIGKILL` from an out-of-memory killer.
    Signalled(i32),
    /// The time of [`set_cutoff`] came first: the child's group was killed
    /// then, or the child was never started.
    Cut,
}

impl fmt::Display for RunError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            RunError::Spawn(e) => write!(f, "cannot start the tool: {e}"),
            RunError::TimedOut(t) => write!(f, "timed out after {t:?}"),
            RunError::Signalled(s) => write!(f, "killed by signal {s}"),
            RunError::Cut => write!(f, "cut by the run's deadline"),
        }
    }
}

impl std::error::Error for RunError {}

/// The process groups of the children now running.
static GROUPS: Mutex<Vec<libc::pid_t>> = Mutex::new(Vec::new());

/// Starts `command`, which must lead a process group of its own, and lists
/// the group for [`on_sigterm`] to kill.
pub(super) fn spawn_listed(command: &mut Command) -> io::Result<Child> {
    // Locked over the spawn, so that `on_sigterm` misses no child.
    let mut groups = GROUPS.lock().expect("the group list");
    let child = command.spawn()?;
    groups.push(child.id() as libc::pid_t);
    Ok(child)
}

/// Lists a group that [`unlist`] took off, before it runs a call again.
pub(super) fn list(group: libc::pid_t) {
    GROUPS.lock().expect("the group list").push(group);
}

/// Takes `group` off the list once its call is over. It never returns after
/// [`on_sigterm`] has killed the group.
pub(super) fn unlist(group: libc::pid_t) {
    let mut groups = GROUPS.lock().expect("the group list");
    groups.retain(|&g| g != group);
}

/// The time of [`set_cutoff`].
static CUTOFF: Mutex<Option<Instant>> = Mutex::new(None);
/// The calls that gave [`RunError::Cut`].
static CUT: AtomicU64 = AtomicU64::new(0);

/// Sets the time by which every later [`run`] of this process is over, or
/// none, which is the state at the start. A call still running then is
/// killed, and a call made after it starts nothing. Both give
/// [`RunError::Cut`]. A call already running keeps the time it started with.
pub fn set_cutoff(at: Option<Instant>) {
    *CUTOFF.lock().expect("the cutoff") = at;
}

/// The time of [`set_cutoff`].
pub fn cutoff() -> Option<Instant> {
    *CUTOFF.lock().expect("the cutoff")
}

/// Whether the time of [`set_cutoff`] has come.
pub fn past_cutoff() -> bool {
    cutoff().is_some_and(|at| Instant::now() >= at)
}

/// How many calls have given [`RunError::Cut`].
pub fn cut_calls() -> u64 {
    CUT.load(Ordering::Relaxed)
}

/// On SIGTERM, kills every running child with its process group, calls
/// `report`, and exits with status 143. Call it before the program starts
/// any thread.
///
/// No signal handler runs. SIGTERM is blocked in this thread and in every
/// thread it starts later, and one thread waits for it with `sigwait`, so
/// `report` may allocate and lock as any code may. The other threads keep
/// running meanwhile, but a [`run`] in one of them never returns and never
/// starts a child once the children are killed, so none reads a killed tool
/// as an answer.
pub fn on_sigterm(report: impl FnOnce() + Send + 'static) {
    set_sigterm(libc::SIG_BLOCK);
    thread::spawn(move || {
        let mut signal = 0;
        // SAFETY: the set and `signal` are valid for the call.
        while unsafe { libc::sigwait(&sigterm(), &mut signal) } != 0 {}
        let groups = GROUPS.lock().expect("the group list");
        for &group in groups.iter() {
            // SAFETY: killpg has no memory-safety preconditions.
            unsafe {
                libc::killpg(group, libc::SIGKILL);
            }
        }
        // Never unlocked, which stops every later `run`.
        std::mem::forget(groups);
        report();
        std::process::exit(128 + libc::SIGTERM);
    });
}

/// The signal set that holds SIGTERM alone.
fn sigterm() -> libc::sigset_t {
    // SAFETY: sigset_t is plain data, which sigemptyset initialises.
    unsafe {
        let mut set = std::mem::zeroed();
        libc::sigemptyset(&mut set);
        libc::sigaddset(&mut set, libc::SIGTERM);
        set
    }
}

/// Blocks or unblocks SIGTERM in this thread. It is async-signal-safe.
pub(super) fn set_sigterm(how: libc::c_int) {
    // SAFETY: the set is valid for the call, and the old mask is not asked
    // for.
    unsafe {
        libc::pthread_sigmask(how, &sigterm(), std::ptr::null_mut());
    }
}

/// Runs `command` with `stdin` as its standard input under `limits`.
///
/// A Spot tool with a fork server beside it runs there instead of as an exec
/// (`oracle::forkserver`), under the same limits and with the same output.
///
/// Whatever the outcome, every process left in the child's group is killed
/// before this returns.
pub fn run(command: &mut Command, stdin: &str, limits: Limits) -> Result<Output, RunError> {
    let cutoff = cutoff();
    let cut = || {
        CUT.fetch_add(1, Ordering::Relaxed);
        RunError::Cut
    };
    if cutoff.is_some_and(|at| Instant::now() >= at) {
        return Err(cut());
    }
    let timeout = Instant::now() + limits.timeout;
    let end = cutoff.map_or(timeout, |at| at.min(timeout));
    let over = || match end < timeout {
        true => cut(),
        false => RunError::TimedOut(limits.timeout),
    };
    match forkserver::run(command, stdin, limits, end) {
        Some(Err(RunError::TimedOut(_))) => return Err(over()),
        Some(served) => return served,
        None => {}
    }
    let cpu_secs = limits.cpu_secs();
    #[cfg(target_os = "linux")]
    let memory = limits.memory_bytes;
    // SAFETY: the closure runs between fork and exec and calls only
    // async-signal-safe functions (setsid, setrlimit, prctl,
    // pthread_sigmask).
    // PR_SET_PDEATHSIG exists only on Linux. On other targets a child can
    // outlive this process if this process dies before it kills the group.
    unsafe {
        command.pre_exec(move || {
            if libc::setsid() < 0 {
                return Err(io::Error::last_os_error());
            }
            #[cfg(target_os = "linux")]
            set_limit(libc::RLIMIT_AS, memory)?;
            set_limit(libc::RLIMIT_CPU, cpu_secs)?;
            // The child inherits the block of `on_sigterm`.
            set_sigterm(libc::SIG_UNBLOCK);
            #[cfg(target_os = "linux")]
            if libc::prctl(libc::PR_SET_PDEATHSIG, libc::SIGKILL) < 0 {
                return Err(io::Error::last_os_error());
            }
            Ok(())
        });
    }
    command
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let mut child = spawn_listed(command).map_err(RunError::Spawn)?;
    // The child is its own session leader, so its pid is its group id.
    let group = child.id() as libc::pid_t;

    let mut input = child.stdin.take().expect("stdin is piped");
    let text = stdin.to_owned();
    // A child that exits without reading closes the pipe; that is not an
    // error here, so the write result is dropped.
    let writer = thread::spawn(move || drop(input.write_all(text.as_bytes())));
    let stdout = reader(child.stdout.take().expect("stdout is piped"));
    let stderr = reader(child.stderr.take().expect("stderr is piped"));

    let status = wait(&mut child, group, limits, end);
    // SAFETY: killpg has no memory-safety preconditions. ESRCH (no process
    // left in the group) is the common case and is ignored.
    unsafe {
        libc::killpg(group, libc::SIGKILL);
    }
    if status.is_none() {
        let _ = child.wait();
    }
    unlist(group);
    let _ = writer.join();
    let stdout = stdout.join().expect("reader thread");
    let stderr = stderr.join().expect("reader thread");

    let status = status.ok_or_else(over)?;
    if let Some(signal) = status.signal() {
        return Err(RunError::Signalled(signal));
    }
    Ok(Output {
        status,
        stdout,
        stderr,
    })
}

/// The type of `setrlimit`'s resource argument: glibc's enum, else `c_int`.
#[cfg(all(target_os = "linux", target_env = "gnu"))]
type Resource = libc::__rlimit_resource_t;
#[cfg(not(all(target_os = "linux", target_env = "gnu")))]
type Resource = libc::c_int;

fn set_limit(resource: Resource, value: u64) -> io::Result<()> {
    let limit = libc::rlimit {
        rlim_cur: value,
        rlim_max: value,
    };
    // SAFETY: `limit` is a valid rlimit for the duration of the call.
    if unsafe { libc::setrlimit(resource, &limit) } < 0 {
        return Err(io::Error::last_os_error());
    }
    Ok(())
}

/// The summed physical footprint in bytes of the processes in `group`. A
/// process that exits between the listing and its query counts as zero.
#[cfg(target_os = "macos")]
fn footprint(group: libc::pid_t) -> u64 {
    let mut pids = [0 as libc::pid_t; 256];
    let size = std::mem::size_of_val(&pids) as libc::c_int;
    // SAFETY: `pids` is valid for `size` bytes; proc_listpgrppids writes at
    // most that many and returns how many pids it wrote, or -1.
    let count = unsafe { libc::proc_listpgrppids(group, pids.as_mut_ptr().cast(), size) };
    let count = usize::try_from(count).unwrap_or(0).min(pids.len());
    pids[..count]
        .iter()
        .map(|&pid| {
            // SAFETY: rusage_info_v0 is plain data, so all-zero is valid,
            // and RUSAGE_INFO_V0 makes the call write only that struct.
            let mut info: libc::rusage_info_v0 = unsafe { std::mem::zeroed() };
            let buffer = (&mut info as *mut libc::rusage_info_v0).cast();
            match unsafe { libc::proc_pid_rusage(pid, libc::RUSAGE_INFO_V0, buffer) } {
                0 => info.ri_phys_footprint,
                _ => 0,
            }
        })
        .sum()
}

fn reader(mut pipe: impl Read + Send + 'static) -> JoinHandle<String> {
    thread::spawn(move || {
        let mut bytes = Vec::new();
        let _ = pipe.read_to_end(&mut bytes);
        String::from_utf8_lossy(&bytes).into_owned()
    })
}

/// Waits for the child until `deadline`, and returns `None` if it is
/// still running then. On Linux it sleeps until the kernel reports the exit.
/// Elsewhere it polls, on an interval that grows from 1 ms to 20 ms, and on
/// macOS each poll also enforces `limits.memory_bytes` on `group`.
fn wait(
    child: &mut Child,
    group: libc::pid_t,
    limits: Limits,
    deadline: Instant,
) -> Option<ExitStatus> {
    #[cfg(target_os = "linux")]
    sleep_until_exit(child, deadline);
    let mut pause = Duration::from_millis(1);
    loop {
        if let Ok(Some(status)) = child.try_wait() {
            return Some(status);
        }
        #[cfg(target_os = "macos")]
        if footprint(group) > limits.memory_bytes {
            // SAFETY: killpg has no memory-safety preconditions. The child
            // then dies of SIGKILL, which the next poll reports.
            unsafe {
                libc::killpg(group, libc::SIGKILL);
            }
        }
        #[cfg(not(target_os = "macos"))]
        let _ = (group, limits);
        let now = Instant::now();
        if now >= deadline {
            return None;
        }
        thread::sleep(pause.min(deadline - now));
        pause = (pause * 2).min(Duration::from_millis(20));
    }
}

/// Sleeps until the child exits or `deadline` passes, or not at all where
/// the kernel has no `pidfd_open` (before Linux 5.3). See "Waiting for a
/// tool" in `docs/dev/oracle-performance.md`.
#[cfg(target_os = "linux")]
fn sleep_until_exit(child: &Child, deadline: Instant) {
    use std::os::fd::{AsRawFd, FromRawFd, OwnedFd};
    // SAFETY: pidfd_open takes a pid and flags, and returns a new descriptor
    // or -1. The child is not reaped yet, so the pid is its own.
    let fd = unsafe { libc::syscall(libc::SYS_pidfd_open, child.id() as libc::pid_t, 0) };
    if fd < 0 {
        return;
    }
    // SAFETY: `fd` is open and nothing else owns it.
    let fd = unsafe { OwnedFd::from_raw_fd(fd as libc::c_int) };
    let mut watch = libc::pollfd {
        fd: fd.as_raw_fd(),
        events: libc::POLLIN,
        revents: 0,
    };
    let left = deadline.saturating_duration_since(Instant::now());
    let millis = libc::c_int::try_from(left.as_millis()).unwrap_or(libc::c_int::MAX);
    // An early return, as on a signal, leaves the rest to the caller's loop.
    // SAFETY: `watch` is one valid pollfd for the whole call.
    unsafe {
        libc::poll(&mut watch, 1, millis);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const LIMITS: Limits = Limits {
        timeout: Duration::from_secs(10),
        memory_bytes: 256 << 20,
    };

    fn sh(script: &str, stdin: &str, limits: Limits) -> Result<Output, RunError> {
        run(Command::new("sh").args(["-c", script]), stdin, limits)
    }

    fn short(timeout: Duration) -> Limits {
        Limits { timeout, ..LIMITS }
    }

    #[test]
    fn stdin_reaches_the_child() {
        let output = sh("tr a-z A-Z; echo oops >&2", "hello\n", LIMITS).unwrap();
        assert!(output.status.success());
        assert_eq!(output.stdout, "HELLO\n");
        assert_eq!(output.stderr, "oops\n");
    }

    #[test]
    fn a_nonzero_exit_is_output() {
        let output = sh("exit 3", "", LIMITS).unwrap();
        assert_eq!(output.status.code(), Some(3));
    }

    #[test]
    fn a_timeout_kills_a_sleep() {
        let start = Instant::now();
        let error = sh("exec sleep 30", "", short(Duration::from_millis(200))).unwrap_err();
        assert!(matches!(error, RunError::TimedOut(_)), "{error}");
        assert!(start.elapsed() < Duration::from_secs(5));
    }

    #[test]
    fn a_death_by_signal_is_an_error() {
        let error = sh("kill -9 $$", "", LIMITS).unwrap_err();
        assert!(matches!(error, RunError::Signalled(9)), "{error}");
    }

    #[test]
    fn a_memory_hog_is_stopped() {
        // `tail` keeps the last line, and /dev/zero has no newline, so it
        // grows until the address-space limit stops it.
        let start = Instant::now();
        let result = sh("head -c 2000000000 /dev/zero | tail -n 1", "", LIMITS);
        match result {
            Ok(output) => assert!(!output.status.success(), "{output:?}"),
            Err(error) => assert!(matches!(error, RunError::Signalled(_)), "{error}"),
        }
        assert!(start.elapsed() < LIMITS.timeout);
    }

    #[test]
    fn no_grandchild_survives_a_timeout() {
        let dir = std::env::temp_dir().join(format!("gawain-process-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let pid_file = dir.join("grandchild.pid");
        let script = format!("sleep 30 & echo $! > '{}'; wait", pid_file.display());
        let error = sh(&script, "", short(Duration::from_millis(300))).unwrap_err();
        assert!(matches!(error, RunError::TimedOut(_)), "{error}");
        let pid: libc::pid_t = std::fs::read_to_string(&pid_file)
            .unwrap()
            .trim()
            .parse()
            .unwrap();
        // The orphaned sleep is reaped by its new parent, not by us, so give
        // that a moment; a zombie counts as dead.
        let deadline = Instant::now() + Duration::from_secs(2);
        while alive(pid) {
            assert!(Instant::now() < deadline, "grandchild {pid} alive");
            thread::sleep(Duration::from_millis(20));
        }
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// Whether `pid` is a live process. Linux reads `/proc`, where a zombie
    /// counts as dead; elsewhere `kill(pid, 0)` fails with ESRCH once the
    /// process is gone or reaped.
    #[cfg(target_os = "linux")]
    fn alive(pid: libc::pid_t) -> bool {
        match std::fs::read_to_string(format!("/proc/{pid}/stat")) {
            Err(_) => false,
            Ok(text) => !text.contains(") Z "),
        }
    }

    #[cfg(not(target_os = "linux"))]
    fn alive(pid: libc::pid_t) -> bool {
        // SAFETY: signal 0 only checks that the process exists.
        unsafe { libc::kill(pid, 0) == 0 }
    }
}
