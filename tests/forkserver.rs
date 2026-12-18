//! End-to-end test of the fall-back from a Spot fork server to an exec: the
//! `score` binary gives one answer with the server, without it, and with a
//! server that dies. The server itself is tested in `oracle::forkserver`.
//! It skips, with a reason on stderr, when `ltl2tgba` is not on `PATH`.

mod common;

use std::io::Write;
use std::os::unix::fs::{symlink, PermissionsExt};
use std::path::Path;
use std::process::{Command, Stdio};

use common::have;

/// The stdout and stderr of `score` on one pair, with `path` as `PATH`.
fn score(path: &Path) -> (String, String) {
    let mut child = Command::new(env!("CARGO_BIN_EXE_score"))
        .env("PATH", path)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let mut stdin = child.stdin.take().unwrap();
    stdin.write_all(b"G (a -> X b)\tG (a -> F b)\n").unwrap();
    drop(stdin);
    let output = child.wait_with_output().unwrap();
    assert!(output.status.success(), "{output:?}");
    let text = |bytes| String::from_utf8(bytes).unwrap();
    (text(output.stdout), text(output.stderr))
}

#[test]
fn a_missing_or_broken_server_falls_back_to_an_exec() {
    if !have(
        &["ltl2tgba"],
        "a_missing_or_broken_server_falls_back_to_an_exec",
    ) {
        return;
    }
    let tool = std::env::split_paths(&std::env::var_os("PATH").unwrap())
        .map(|dir| dir.join("ltl2tgba"))
        .find(|tool| tool.is_file())
        .unwrap();
    let (expected, _) = score(tool.parent().unwrap());

    let dir = std::env::temp_dir().join(format!("gawain-forkserver-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    symlink(&tool, dir.join("ltl2tgba")).unwrap();
    assert_eq!(score(&dir), (expected.clone(), String::new()));

    let server = dir.join("ltl2tgba-forkserver");
    std::fs::write(&server, "#!/bin/sh\nexit 1\n").unwrap();
    std::fs::set_permissions(&server, PermissionsExt::from_mode(0o755)).unwrap();
    let (stdout, stderr) = score(&dir);
    assert_eq!(stdout, expected);
    assert!(stderr.contains("using execs instead"), "{stderr}");
    std::fs::remove_dir_all(&dir).unwrap();
}
