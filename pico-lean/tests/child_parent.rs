//! A child of `pico-lean` tells a parent that is gone by the process id it was handed, not by
//! process 1 being its parent: run as `pico-lean` starts it, the child itself. On Linux, where
//! a child ends with its parent.
#![cfg(target_os = "linux")]

use std::process::{Command, Output};

/// The variable in which `pico-lean` hands its process id to a child, and the status of a
/// child that ends because that process is not its parent (`precheck.rs`).
const PARENT_VAR: &str = "PICO_LEAN_PARENT_PID";
const EXIT_PARENT_GONE: i32 = 77;
/// The variable that marks a process as one another `pico-lean` started to work on its cards
/// (`splitprove.rs`).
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

/// The variable in which a `pico-lean` that holds its output directory alone says so to the
/// card workers it starts (`exclusive.rs`).
const HELD_FOR_WORKERS_VAR: &str = "PICO_LEAN_PARENT_HOLDS_OUT";

/// `prove-leaf` on the directory `out`, which holds no split, handed `parent`: as another
/// `pico-lean` starts it to prove on one card (`worker`), or as a user runs it, and `told`
/// that the process that started it holds the directory alone. Its parent is this test.
fn prove_leaf_on(out: &std::path::Path, worker: bool, parent: Option<u32>, told: bool) -> Output {
    let mut child = Command::new(env!("CARGO_BIN_EXE_pico-lean"));
    child.arg("prove-leaf").arg(out);
    child
        .env_remove(PARENT_VAR)
        .env_remove(LEAF_WORKER_VAR)
        .env_remove(HELD_FOR_WORKERS_VAR);
    if worker {
        child.env(LEAF_WORKER_VAR, "1");
    }
    if let Some(id) = parent {
        child.env(PARENT_VAR, id.to_string());
    }
    if told {
        child.env(HELD_FOR_WORKERS_VAR, "1");
    }
    child.output().unwrap()
}

fn prove_leaf(worker: bool, parent: Option<u32>) -> Output {
    let dir = tempfile::tempdir().unwrap();
    prove_leaf_on(dir.path(), worker, parent, false)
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

/// The lock of an output directory, held alone by this test as a `prove` holds it, and the
/// `prove-leaf` runs started under it. Only the worker of a card that this process started,
/// and told that it holds the directory, works under that lock; every other is refused by it.
#[test]
fn only_the_worker_of_the_prove_that_holds_the_directory_works_under_its_lock() {
    let dir = tempfile::tempdir().unwrap();
    let out = dir.path().join("out");
    std::fs::create_dir_all(out.join("private")).unwrap();
    let lock = std::fs::File::create(out.join("private").join("run.lock")).unwrap();
    lock.try_lock().unwrap();
    let this = std::process::id();
    let other = std::os::unix::process::parent_id();
    let refused_by_the_lock = |out: &Output| {
        out.status.code() == Some(1)
            && String::from_utf8_lossy(&out.stderr)
                .starts_with("error: another pico-lean is working on this output directory")
    };

    // The worker this process started and told so: it gets past the lock, and fails on what
    // comes next, a directory without a stored split.
    let worker = prove_leaf_on(&out, true, Some(this), true);
    assert!(
        went_on(&worker) && !refused_by_the_lock(&worker),
        "{worker:?}"
    );
    // The same worker, not told that its parent holds the directory: refused.
    let untold = prove_leaf_on(&out, true, Some(this), false);
    assert!(refused_by_the_lock(&untold), "{untold:?}");
    // Told so, but with no parent to take at its word: one that handed over no id,
    let nobodys = prove_leaf_on(&out, true, None, true);
    assert!(refused_by_the_lock(&nobodys), "{nobodys:?}");
    // or one that is gone, which ends the worker before it looks at the lock.
    let orphan = prove_leaf_on(&out, true, Some(other), true);
    assert_eq!(orphan.status.code(), Some(EXIT_PARENT_GONE), "{orphan:?}");
    // A `prove-leaf` that is no worker takes nobody's word, whatever its environment says.
    let by_hand = prove_leaf_on(&out, false, Some(this), true);
    assert!(refused_by_the_lock(&by_hand), "{by_hand:?}");

    // Under a lock that is shared, as a `prove-leaf` holds it, every one of them gets in.
    lock.unlock().unwrap();
    lock.try_lock_shared().unwrap();
    for (worker, parent, told) in [(true, Some(this), true), (true, Some(this), false)] {
        let beside = prove_leaf_on(&out, worker, parent, told);
        assert!(
            went_on(&beside) && !refused_by_the_lock(&beside),
            "{beside:?}"
        );
    }
    let by_hand = prove_leaf_on(&out, false, None, false);
    assert!(
        went_on(&by_hand) && !refused_by_the_lock(&by_hand),
        "{by_hand:?}"
    );
}

#[test]
fn streaming_leaf_worker_obeys_parent_and_holder_lock() {
    let dir = tempfile::tempdir().unwrap();
    let out = dir.path().join("out");
    std::fs::create_dir_all(out.join("private")).unwrap();
    let lock = std::fs::File::create(out.join("private").join("run.lock")).unwrap();
    lock.try_lock().unwrap();
    let this = std::process::id();
    let other = std::os::unix::process::parent_id();
    let run_stream = |worker: bool, parent: Option<u32>, told: bool| -> Output {
        let mut child = Command::new(env!("CARGO_BIN_EXE_pico-lean"));
        child.arg("__prove-leaf-stream").arg(&out);
        child
            .env_remove(PARENT_VAR)
            .env_remove(LEAF_WORKER_VAR)
            .env_remove(HELD_FOR_WORKERS_VAR);
        if worker {
            child.env(LEAF_WORKER_VAR, "1");
        }
        if let Some(id) = parent {
            child.env(PARENT_VAR, id.to_string());
        }
        if told {
            child.env(HELD_FOR_WORKERS_VAR, "1");
        }
        child.output().unwrap()
    };
    let refused_by_the_lock = |out: &Output| {
        out.status.code() == Some(1)
            && String::from_utf8_lossy(&out.stderr)
                .starts_with("error: another pico-lean is working on this output directory")
    };

    // Orphaned worker exits immediately with EXIT_PARENT_GONE and says nothing.
    let orphan = run_stream(true, Some(other), true);
    assert_eq!(orphan.status.code(), Some(EXIT_PARENT_GONE), "{orphan:?}");
    assert!(
        orphan.stdout.is_empty() && orphan.stderr.is_empty(),
        "{orphan:?}"
    );
    // Worker started by the lock holder and told so gets past the exclusive lock and fails on the
    // missing split directory.
    let holder_worker = run_stream(true, Some(this), true);
    assert!(
        went_on(&holder_worker) && !refused_by_the_lock(&holder_worker),
        "{holder_worker:?}"
    );
    // Untold worker is refused by the exclusive lock.
    let untold = run_stream(true, Some(this), false);
    assert!(refused_by_the_lock(&untold), "{untold:?}");
    // Invoking `__prove-leaf-stream` directly without `PICO_LEAN_LEAF_WORKER=1` is refused.
    let by_hand = run_stream(false, None, false);
    assert_eq!(by_hand.status.code(), Some(1), "{by_hand:?}");
    assert!(
        String::from_utf8_lossy(&by_hand.stderr)
            .contains("`__prove-leaf-stream` is an internal card worker command"),
        "{by_hand:?}"
    );
}

/// `__card-tier`, the child that learns the memory tier of the cards for a process that keeps
/// off them itself. A build without cards has none to ask: the child prints the tier Pico is
/// told by `PICO_GPU_MEM`, or its default, on a line that its mark begins. Like every child it ends when the process that
/// started it is not its parent.
#[test]
#[cfg(not(feature = "cuda"))]
fn the_child_that_learns_the_tier_of_the_cards_prints_it() {
    let tier = |parent: u32, mem: Option<&str>| {
        let mut child = Command::new(env!("CARGO_BIN_EXE_pico-lean"));
        child.args(["__card-tier", "22"]);
        child.env(PARENT_VAR, parent.to_string());
        child.env_remove("PICO_GPU_MEM");
        if let Some(mem) = mem {
            child.env("PICO_GPU_MEM", mem);
        }
        child.output().unwrap()
    };
    let this = std::process::id();
    let default = tier(this, None);
    assert!(default.status.success(), "{default:?}");
    assert_eq!(
        String::from_utf8_lossy(&default.stdout),
        "pico-lean card tier: 32\n",
        "{default:?}"
    );
    let smaller = tier(this, Some("24gb"));
    assert!(smaller.status.success(), "{smaller:?}");
    assert_eq!(
        String::from_utf8_lossy(&smaller.stdout),
        "pico-lean card tier: 24\n",
        "{smaller:?}"
    );
    let orphan = tier(std::os::unix::process::parent_id(), None);
    assert_eq!(orphan.status.code(), Some(EXIT_PARENT_GONE), "{orphan:?}");
    assert!(
        orphan.stdout.is_empty() && orphan.stderr.is_empty(),
        "{orphan:?}"
    );
}

/// The child of a `prove` that proves the aggregator is held to the same as the worker of a card:
/// it works under the lock of the `prove` that started it and told it so, and under no other, it
/// ends when that `prove` is gone, and it is no command to run by hand.
#[test]
fn the_child_that_proves_the_aggregator_works_only_for_the_prove_that_started_it() {
    let dir = tempfile::tempdir().unwrap();
    let out = dir.path().join("out");
    std::fs::create_dir_all(out.join("private")).unwrap();
    let lock = std::fs::File::create(out.join("private").join("run.lock")).unwrap();
    lock.try_lock().unwrap();
    let this = std::process::id();
    let aggregate = |worker: bool, parent: u32, told: bool| {
        let mut child = Command::new(env!("CARGO_BIN_EXE_pico-lean"));
        child
            .arg("__aggregate")
            .arg(&out)
            .env(PARENT_VAR, parent.to_string());
        for (var, set) in [(LEAF_WORKER_VAR, worker), (HELD_FOR_WORKERS_VAR, told)] {
            if set {
                child.env(var, "1");
            } else {
                child.env_remove(var);
            }
        }
        child.output().unwrap()
    };
    let said = |out: &Output| String::from_utf8_lossy(&out.stderr).into_owned();
    let another = "error: another pico-lean is working on this output directory";
    // It gets past the lock, and fails on what comes next, a directory without a stored split.
    let child = aggregate(true, this, true);
    assert!(
        went_on(&child) && !said(&child).starts_with(another),
        "{child:?}"
    );
    let untold = aggregate(true, this, false);
    assert!(said(&untold).starts_with(another), "{untold:?}");
    let orphan = aggregate(true, std::os::unix::process::parent_id(), true);
    assert_eq!(orphan.status.code(), Some(EXIT_PARENT_GONE), "{orphan:?}");
    let by_hand = aggregate(false, this, true);
    assert_eq!(by_hand.status.code(), Some(1), "{by_hand:?}");
    assert!(
        said(&by_hand).contains("is an internal card worker command"),
        "{by_hand:?}"
    );
}
