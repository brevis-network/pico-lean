//! A child of `pico-lean` tells a parent that is gone by the process id it was handed, not by
//! process 1 being its parent: run as `pico-lean` starts it, the child itself. On Linux, where
//! a child ends with its parent.
#![cfg(target_os = "linux")]

use std::process::{Command, Output};

/// The variable in which `pico-lean` hands its process id to a child, and the status of a
/// child that ends because that process is not its parent (`precheck.rs`).
const PARENT_VAR: &str = "PICO_LEAN_PARENT_PID";
const EXIT_PARENT_GONE: i32 = 77;
/// The variable that marks a `prove-leaf` as the worker of one card, started by another
/// `pico-lean` (`splitprove.rs`).
const LEAF_WORKER_VAR: &str = "PICO_LEAN_LEAF_WORKER";

/// The child of the unsealed check on files that do not exist, handed `parent` as the id of
/// the process that started it. Its parent is this test.
fn child(parent: Option<u32>) -> Output {
    let dir = tempfile::tempdir().unwrap();
    let mut child = Command::new(env!("CARGO_BIN_EXE_pico-lean"));
    child
        .arg("__unsealed")
        .args(["export", "request", "witness"]);
    child.current_dir(dir.path()).env_remove(PARENT_VAR);
    if let Some(id) = parent {
        child.env(PARENT_VAR, id.to_string());
    }
    child.output().unwrap()
}

/// Whether the child went on to its work: it then fails on the first file, which is not there.
fn went_on(out: &Output) -> bool {
    out.status.code() == Some(1) && String::from_utf8_lossy(&out.stderr).starts_with("error: ")
}

#[test]
fn a_child_goes_on_while_the_process_that_started_it_is_its_parent() {
    let out = child(Some(std::process::id()));
    assert!(went_on(&out), "{out:?}");
}

#[test]
fn a_child_ends_at_once_when_the_process_that_started_it_is_not_its_parent() {
    // The id of another process than this test, as a child finds it when the process that
    // started it has ended and another has inherited it.
    let other = std::os::unix::process::parent_id();
    assert_ne!(other, std::process::id());
    let out = child(Some(other));
    assert_eq!(out.status.code(), Some(EXIT_PARENT_GONE), "{out:?}");
    // It says nothing, and did none of its work.
    assert!(out.stdout.is_empty() && out.stderr.is_empty(), "{out:?}");
}

#[test]
fn a_child_run_by_hand_has_no_parent_to_tell_by() {
    let out = child(None);
    assert!(went_on(&out), "{out:?}");
}

/// `prove-leaf` on a directory that holds no split, handed `parent`: as another `pico-lean`
/// starts it to prove on one card (`worker`), or as a user runs it. Its parent is this test.
fn prove_leaf(worker: bool, parent: Option<u32>) -> Output {
    let dir = tempfile::tempdir().unwrap();
    let mut child = Command::new(env!("CARGO_BIN_EXE_pico-lean"));
    child.arg("prove-leaf").arg(dir.path());
    child.env_remove(PARENT_VAR).env_remove(LEAF_WORKER_VAR);
    if worker {
        child.env(LEAF_WORKER_VAR, "1");
    }
    if let Some(id) = parent {
        child.env(PARENT_VAR, id.to_string());
    }
    child.output().unwrap()
}

#[test]
fn the_worker_of_a_card_is_a_child_and_a_prove_leaf_run_by_hand_is_not() {
    let other = std::os::unix::process::parent_id();
    assert_ne!(other, std::process::id());
    // The worker whose parent is the process that started it goes on to its work.
    let out = prove_leaf(true, Some(std::process::id()));
    assert!(went_on(&out), "{out:?}");
    // The worker whose parent is another process ends at once, and says nothing.
    let out = prove_leaf(true, Some(other));
    assert_eq!(out.status.code(), Some(EXIT_PARENT_GONE), "{out:?}");
    assert!(out.stdout.is_empty() && out.stderr.is_empty(), "{out:?}");
    // A `prove-leaf` that nobody started as a worker is nobody's child: it reads no id.
    let out = prove_leaf(false, Some(other));
    assert!(went_on(&out), "{out:?}");
}
