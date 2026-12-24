//! A child of `pico-lean` (a check, a profile, a leaf's emulation) ends when its parent does,
//! and is not left to write into a later run's files.
#![cfg(all(target_os = "linux", feature = "test-faults"))]

use std::{
    io::{BufRead, BufReader},
    path::Path,
    process::{Command, Stdio},
    time::{Duration, Instant},
};

#[test]
fn a_child_ends_when_its_parent_is_killed() {
    let dir = tempfile::tempdir().unwrap();
    let export = dir.path().join("export");
    std::fs::write(&export, b"x").unwrap();
    // A shell stands for the parent: it starts the precheck child, which is told to hang,
    // says its process id and waits.
    let script = format!(
        "{} __precheck {} request witness 0 nanoda & echo $!; wait",
        env!("CARGO_BIN_EXE_pico-lean"),
        export.display()
    );
    let mut parent = Command::new("sh")
        .args(["-c", &script])
        .env("PICO_LEAN_PRECHECK_HANG", "1")
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .unwrap();
    let mut line = String::new();
    BufReader::new(parent.stdout.take().unwrap())
        .read_line(&mut line)
        .unwrap();
    let child: u32 = line.trim().parse().unwrap();
    // Whether the child still runs: a process that has been killed and not yet collected
    // is still listed, in state Z.
    let runs = || {
        let stat = std::fs::read_to_string(format!("/proc/{child}/stat")).unwrap_or_default();
        let state = stat
            .rsplit(") ")
            .next()
            .and_then(|rest| rest.chars().next());
        Path::new(&format!("/proc/{child}")).exists() && !matches!(state, None | Some('Z'))
    };
    // It hangs, as told: still there after a moment.
    std::thread::sleep(Duration::from_millis(500));
    assert!(runs(), "the child did not start");
    parent.kill().unwrap();
    parent.wait().unwrap();
    let asked = Instant::now();
    while runs() && asked.elapsed() < Duration::from_secs(10) {
        std::thread::sleep(Duration::from_millis(50));
    }
    let outlived = runs();
    if outlived {
        // Not left behind by a failing test either.
        let _ = Command::new("kill")
            .args(["-9", &child.to_string()])
            .status();
    }
    assert!(!outlived, "the child outlived its parent");
}
