//! End-to-end tests of how a `search_bench` run ends early: on SIGTERM it
//! prints one JSON line with the counters so far, exits with 143, and leaves
//! no child behind, and under `--deadline` it writes its repairs in time.
//!
//! The tests of a whole search skip, with a reason on stderr, when nuXmv,
//! `ltlfilt` or `ltl2tgba` is not on `PATH`. The test of the children runs
//! a script in place of nuXmv, since no real query is sure to be running at
//! the moment of the signal.

mod common;

use std::io::Write;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Output, Stdio};
use std::time::{Duration, Instant};

use common::{have, parse};
use gawain::oracle::nuxmv::Nuxmv;
use gawain::oracle::process::Limits;
use gawain::oracle::{Backend, Verdict};

const MODEL: &str = "MODULE main
VAR req : boolean; slow : boolean; ack : boolean; late : boolean;
ASSIGN
  init(ack) := FALSE; next(ack) := (req & !slow) | late;
  init(late) := FALSE; next(late) := req & slow;
";

fn write(name: &str, text: &str) -> PathBuf {
    let path = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    std::fs::write(&path, text).expect("write a test file");
    path
}

/// `search_bench` on `model` with more generations than any test waits for.
fn endless(model: &Path) -> Command {
    bench(model, "10000000")
}

/// `search_bench` on `model` for `generations`.
fn bench(model: &Path, generations: &str) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_search_bench"));
    command
        .args(["--backend", "nuxmv", "--model"])
        .arg(model)
        .args(["--atoms", "req,slow,ack,late", "--ltl", "G (req -> X ack)"])
        .args(["--seed", "4", "--status", "binary", "--climb", "on"])
        .args(["--generations", generations, "--population", "20"])
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    command
}

/// Sends SIGTERM to `child` and gives its output, with the time it took to
/// exit.
fn terminate(child: Child) -> (Output, Duration) {
    let sent = Instant::now();
    // SAFETY: kill has no memory-safety preconditions, and the child has
    // not been waited for, so its pid is its own.
    assert_eq!(
        unsafe { libc::kill(child.id() as libc::pid_t, libc::SIGTERM) },
        0
    );
    let output = child.wait_with_output().expect("wait for search_bench");
    (output, sent.elapsed())
}

/// The raw text of the scalar field `name` in the JSON line.
fn value<'a>(line: &'a str, name: &str) -> &'a str {
    let key = format!("\"{name}\":");
    let at = line
        .find(&key)
        .unwrap_or_else(|| panic!("no {name}: {line}"));
    let rest = &line[at + key.len()..];
    &rest[..rest.find([',', '}']).expect("the field ends")]
}

/// The one line of a killed run, after the checks that hold for all.
fn killed_line(output: Output) -> String {
    assert_eq!(output.status.code(), Some(143), "{output:?}");
    let line = String::from_utf8(output.stdout).unwrap();
    let _ = writeln!(std::io::stderr(), "{line}");
    assert!(line.starts_with('{') && line.ends_with("}\n"), "{line}");
    assert_eq!(line.lines().count(), 1, "{line}");
    assert_eq!(value(&line, "stopped_by"), "\"killed\"");
    for name in ["repairs", "pre_climb", "gate_errors", "gate_wall"] {
        assert_eq!(value(&line, name), "null", "{name}: {line}");
    }
    line
}

#[test]
fn a_killed_search_writes_its_counters() {
    let test = "a_killed_search_writes_its_counters";
    if !have(&["nuXmv", "ltlfilt", "ltl2tgba"], test) {
        return;
    }
    let model = write("ack-killed.smv", MODEL);
    let child = endless(&model).spawn().expect("run search_bench");
    std::thread::sleep(Duration::from_secs(3));
    let (output, took) = terminate(child);
    assert!(took < Duration::from_secs(5), "{took:?}");
    let line = killed_line(output);
    assert_eq!(value(&line, "instance"), "\"proper\"");
    assert_eq!(value(&line, "search_wall"), "null");
    for name in ["bred", "scored", "queries", "backend_calls"] {
        let count: u64 = value(&line, name).parse().expect("a count");
        assert!(count > 1, "{name}: {line}");
    }
    for name in ["count_time", "backend_time", "wall"] {
        let time: f64 = value(&line, name).parse().expect("a time");
        assert!(time > 0.0, "{name}: {line}");
    }
}

#[test]
fn a_killed_run_leaves_no_child() {
    // The back end is a script that starts a child of its own, which the
    // death of `search_bench` alone would not reach, and then waits.
    let bin = Path::new(env!("CARGO_TARGET_TMPDIR")).join("killed-bin");
    std::fs::create_dir_all(&bin).unwrap();
    let pids = bin.join("pids");
    let _ = std::fs::remove_file(&pids);
    let script = bin.join("nuXmv");
    let text = format!(
        "#!/bin/sh\nsleep 600 &\necho $$ $! > '{0}.part'\nmv '{0}.part' '{0}'\nwait\n",
        pids.display()
    );
    std::fs::write(&script, text).unwrap();
    std::fs::set_permissions(&script, std::fs::Permissions::from_mode(0o755)).unwrap();
    let path = std::env::var("PATH").unwrap_or_default();
    let model = write("ack-killed-child.smv", MODEL);
    let child = endless(&model)
        .env("PATH", format!("{}:{path}", bin.display()))
        .spawn()
        .expect("run search_bench");
    let waited = Instant::now();
    while !pids.exists() {
        assert!(waited.elapsed() < Duration::from_secs(30), "no back end");
        std::thread::sleep(Duration::from_millis(20));
    }
    let (output, took) = terminate(child);
    assert!(took < Duration::from_secs(5), "{took:?}");
    // Killed in its first query, so the instance is unknown and the search
    // has bred nothing.
    let line = killed_line(output);
    assert_eq!(value(&line, "instance"), "null");
    assert_eq!(value(&line, "bred"), "0");
    assert_eq!(value(&line, "first_holder_time"), "null");
    let pids = std::fs::read_to_string(&pids).unwrap();
    for pid in pids.split_whitespace() {
        let waited = Instant::now();
        while alive(pid) {
            assert!(waited.elapsed() < Duration::from_secs(5), "{pid} is alive");
            std::thread::sleep(Duration::from_millis(20));
        }
    }
}

/// Whether `pid` is a live process; a zombie, which its new parent has yet
/// to reap, is not.
fn alive(pid: &str) -> bool {
    let output = Command::new("ps")
        .args(["-o", "stat=", "-p", pid])
        .output()
        .expect("run ps");
    let state = String::from_utf8_lossy(&output.stdout);
    !state.trim().is_empty() && !state.trim_start().starts_with('Z')
}

/// The formulas of the reported repairs, the last array of that name.
fn repairs(line: &str) -> Vec<String> {
    let at = line.rfind("\"repairs\":[").expect("the repairs");
    let end = line[at..].find("],\"stopped_by\"").expect("their end") + at;
    (line[at..end].split("{\"formula\":\"").skip(1))
        .map(|r| r[..r.find('"').unwrap()].to_string())
        .collect()
}

fn line(mut command: Command) -> String {
    let output = command.output().expect("run search_bench");
    assert!(output.status.success(), "{output:?}");
    String::from_utf8(output.stdout).unwrap()
}

#[test]
fn a_run_with_a_deadline_writes_its_repairs_in_time() {
    let test = "a_run_with_a_deadline_writes_its_repairs_in_time";
    if !have(&["nuXmv", "ltlfilt", "ltl2tgba"], test) {
        return;
    }
    let model = write("ack-deadline.smv", MODEL);
    let started = Instant::now();
    let mut command = endless(&model);
    command.args(["--deadline", "10"]);
    let line = line(command);
    assert!(started.elapsed() < Duration::from_secs(10), "{line}");
    assert_eq!(value(&line, "stopped_by"), "\"deadline\"");
    assert_eq!(value(&line, "stopped_search"), "true");
    assert_eq!(value(&line, "stop"), "5.000");
    let repairs = repairs(&line);
    assert!(!repairs.is_empty(), "{line}");
    let atoms = ["req", "slow", "ack", "late"].map(String::from);
    let limits = Limits {
        timeout: Duration::from_secs(60),
        memory_bytes: 4 << 30,
    };
    let mut nuxmv = Nuxmv::new(&model, &atoms, limits);
    for repair in &repairs {
        let verdict = nuxmv.check(&parse(repair));
        assert!(matches!(verdict, Verdict::Holds), "{repair}: {verdict:?}");
    }
}

#[test]
fn a_deadline_not_reached_changes_nothing() {
    let test = "a_deadline_not_reached_changes_nothing";
    if !have(&["nuXmv", "ltlfilt", "ltl2tgba"], test) {
        return;
    }
    let model = write("ack-far-deadline.smv", MODEL);
    let plain = line(bench(&model, "5"));
    let mut command = bench(&model, "5");
    command.args(["--deadline", "3000"]);
    let far = line(command);
    assert!(!plain.contains("\"deadline\""), "{plain}");
    assert!(!repairs(&plain).is_empty(), "{plain}");
    assert_eq!(repairs(&plain), repairs(&far));
    for name in ["stopped_by", "queries", "spot_calls", "climb_checked"] {
        assert_eq!(value(&plain, name), value(&far, name), "{name}");
    }
    assert_eq!(value(&far, "stopped_search"), "false");
    assert_eq!(value(&far, "cut_calls"), "0");
    assert_eq!(value(&far, "climb_discarded"), "false");
}
