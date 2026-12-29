//! One `pico-lean` at a time on an output directory.
//!
//! `prove` and `aggregate` hold the directory's lock alone for as long as they run. `prove-leaf`
//! shares it with other `prove-leaf` runs and holds the lock of the leaf it is proving alone, so
//! leaves can be proved side by side, by two sets of cards for one, and no leaf twice at once.
//! The locks are the operating system's, on files under `private/`: they go when the process
//! ends, however it ends, and the files stay.
//!
//! A process works on a directory that another holds alone if a `prove` started it to work on its
//! cards: a worker that proves leaves, or the one that proves the aggregator ([`for_worker`]). It
//! takes no lock on the directory and works under the one of that `prove`, which waits for it.
//!
//! A file written here is written whole or not at all, under a temporary name of the writing
//! process's own.

use std::{
    fs::{File, TryLockError},
    path::{Path, PathBuf},
    sync::atomic::{AtomicUsize, Ordering},
};

use anyhow::{Context, Result};

/// The lock of an output directory, in its `private/`.
pub const RUN_LOCK: &str = "run.lock";
/// The lock of one leaf, in the leaf's directory.
pub const LEAF_LOCK: &str = "root.lock";

/// The variable in which a `pico-lean` that holds its output directory alone tells the card
/// workers it starts that it holds it for them ([`for_worker`]).
pub const HELD_FOR_WORKERS_VAR: &str = "PICO_LEAN_PARENT_HOLDS_OUT";

/// The locks of output directories this process holds alone now: none, or the one of its
/// command.
static HELD_ALONE: AtomicUsize = AtomicUsize::new(0);

/// A lock, held until the value is dropped.
#[derive(Debug)]
pub struct Lock {
    _file: File,
    /// The operating system granted it: `false` on a file system without locks.
    granted: bool,
    /// It is the lock of an output directory, held alone ([`holds_out_alone`]).
    of_out_alone: bool,
}

impl Drop for Lock {
    fn drop(&mut self) {
        if self.of_out_alone {
            HELD_ALONE.fetch_sub(1, Ordering::SeqCst);
        }
    }
}

/// Whether this process holds the lock of its output directory alone, as `prove` does: what it
/// tells the card workers it starts ([`HELD_FOR_WORKERS_VAR`]).
pub fn holds_out_alone() -> bool {
    HELD_ALONE.load(Ordering::SeqCst) > 0
}

/// Lock the file `path`, made if it is not there: for this process alone, or `shared` with
/// other shared holders. `Ok(None)`: another process holds it in a way that excludes this one.
fn take(path: &Path, shared: bool) -> Result<Option<Lock>> {
    let file = File::options()
        .create(true)
        .truncate(false)
        .write(true)
        .open(path)
        .with_context(|| format!("cannot open the lock file `{}`", path.display()))?;
    let taken = if shared {
        file.try_lock_shared()
    } else {
        file.try_lock()
    };
    let granted = match taken {
        Ok(()) => true,
        Err(TryLockError::WouldBlock) => return Ok(None),
        // A file system without locks: the run goes on unprotected, and says so.
        Err(TryLockError::Error(e)) => {
            eprintln!(
                "WARNING: `{}` cannot be locked ({e}): nothing keeps a second pico-lean from \
                 working on this directory at the same time",
                crate::leaf::without_units(&path.display().to_string())
            );
            false
        }
    };
    Ok(Some(Lock {
        _file: file,
        granted,
        of_out_alone: false,
    }))
}

/// The refusal of a run on a directory that another run holds through the file `path`.
fn held_by_another(path: &Path) -> anyhow::Error {
    crate::advice::Kind::Locked.of(anyhow::anyhow!(
        "another pico-lean is working on this output directory (it holds `{}`): wait for \
         it to end, or give another --out. Nothing was changed",
        path.display()
    ))
}

/// The lock of the output directory whose `private/` is `private`: alone, or `shared`. The
/// error names the file another run holds.
pub fn run_lock(private: &Path, shared: bool) -> Result<Lock> {
    let path = private.join(RUN_LOCK);
    match take(&path, shared)? {
        Some(mut lock) => {
            if !shared && lock.granted {
                lock.of_out_alone = true;
                HELD_ALONE.fetch_add(1, Ordering::SeqCst);
            }
            Ok(lock)
        }
        None => Err(held_by_another(&path)),
    }
}

/// The lock a command takes before it does anything in the output directory `out`. `prove`
/// makes the directory (`create`). The commands that work on a stored split take no lock where
/// there is no `private/`: they say themselves that nothing is stored there.
pub fn for_command(out: &Path, shared: bool, create: bool) -> Result<Option<Lock>> {
    let private = crate::layout::Layout::new(out).private;
    if create {
        std::fs::create_dir_all(&private)
            .with_context(|| format!("cannot create `{}`", private.display()))?;
    } else if !private.is_dir() {
        return Ok(None);
    }
    run_lock(&private, shared).map(Some)
}

/// The lock of a process that another `pico-lean` started to work on its cards, a `prove-leaf` or
/// the `__aggregate` of a `prove`, on the output directory `out`. It asks for the directory as
/// every `prove-leaf` does, shared, and holds it where it gets it: beside a `prove-leaf` that
/// started it, or beside nobody.
///
/// Where the directory is held alone, the worker is refused like any other run, with one
/// exception. `under_its_holder`: the process that started this worker said that it holds
/// the directory alone, and it is this process's parent now (`precheck::end_with_parent`).
/// Then the holder is the `prove` that waits for this worker: the worker takes no lock
/// (`Ok(None)`) and works under that one. It holds for as long as the worker lives. The
/// `prove` keeps it until it has waited for its workers, and a worker whose parent ends is
/// ended by the kernel with it. Everything else is refused by the lock of that `prove` as it
/// was: a second `prove`, an `aggregate`, a `prove-leaf` that nobody or another run started.
/// Two workers never prove one leaf: each holds the lock of the leaf it proves alone
/// ([`leaf_lock`]).
pub fn for_worker(out: &Path, under_its_holder: bool) -> Result<Option<Lock>> {
    let private = crate::layout::Layout::new(out).private;
    if !private.is_dir() {
        return Ok(None);
    }
    let path = private.join(RUN_LOCK);
    match take(&path, true)? {
        Some(lock) => Ok(Some(lock)),
        None if under_its_holder => Ok(None),
        None => Err(held_by_another(&path)),
    }
}

/// For a card's worker, first thing, while it has one thread: whether the process that
/// started it said that it holds the output directory alone. The variable is taken out of
/// the environment, so that nothing this process starts inherits the word.
pub fn told_that_the_parent_holds_out() -> bool {
    let told = std::env::var_os(HELD_FOR_WORKERS_VAR).is_some();
    std::env::remove_var(HELD_FOR_WORKERS_VAR);
    told
}

/// The lock of the leaf whose directory is `leaf_dir`, alone. `None`: another run holds it,
/// which means that it is proving this leaf now.
pub fn leaf_lock(leaf_dir: &Path) -> Result<Option<Lock>> {
    take(&leaf_dir.join(LEAF_LOCK), false)
}

/// The name `path` is written under before it has its own: no other process uses it.
fn temporary(path: &Path) -> PathBuf {
    path.with_extension(format!("tmp-{}", std::process::id()))
}

/// Write a file whole or not at all: an interrupted run leaves no cut-off file under `path`,
/// and two writers never share a temporary file.
pub fn write_whole(path: &Path, bytes: &[u8]) -> Result<()> {
    let tmp = temporary(path);
    std::fs::write(&tmp, bytes).with_context(|| format!("cannot write `{}`", tmp.display()))?;
    std::fs::rename(&tmp, path).with_context(|| format!("cannot write `{}`", path.display()))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A lock that was dropped a moment ago is asked for again until it is given, for this
    /// long at most.
    const FREE_WITHIN: std::time::Duration = std::time::Duration::from_secs(30);

    /// Ask for a lock that this test has just dropped, or that excludes one it has just
    /// dropped, until it is given.
    ///
    /// A lock belongs to the open file, and a child process shares the files of this one from
    /// its creation until it executes its program. Other tests of this binary start children:
    /// one created while a lock was held here keeps it alive for that moment after the drop,
    /// and a request made in it is answered "another holds it". The commands never ask again
    /// for a lock they dropped, so only these tests meet the moment. A request that is to be
    /// refused is not asked through here: its answer does not depend on the moment.
    fn once_free(ask: impl Fn() -> Result<Option<Lock>>) -> Lock {
        let since = std::time::Instant::now();
        loop {
            match ask() {
                Ok(Some(lock)) => return lock,
                // Held by another: so answers a leaf's lock, and a worker under its holder.
                Ok(None) => {}
                Err(e) if crate::advice::kind_of(&e) == crate::advice::Kind::Locked => {}
                Err(e) => panic!("{e:#}"),
            }
            assert!(
                since.elapsed() < FREE_WITHIN,
                "the lock is still held {FREE_WITHIN:?} after it was dropped"
            );
            std::thread::sleep(std::time::Duration::from_millis(2));
        }
    }

    #[test]
    fn a_second_run_on_a_directory_is_refused_while_the_first_holds_it() {
        let dir = tempfile::tempdir().unwrap();
        let private = dir.path();
        // Alone: nothing else gets in, alone or shared, and the refusal names the file.
        let alone = run_lock(private, false).unwrap();
        let refused = run_lock(private, false).unwrap_err().to_string();
        assert!(
            refused.contains("another pico-lean is working"),
            "{refused}"
        );
        assert!(refused.contains(RUN_LOCK), "{refused}");
        assert!(run_lock(private, true).is_err());
        drop(alone);
        // Shared: with other shared holders, and not with one that wants it alone.
        let (one, two) = (
            once_free(|| run_lock(private, true).map(Some)),
            run_lock(private, true).unwrap(),
        );
        assert!(run_lock(private, false).is_err());
        drop((one, two));
        once_free(|| run_lock(private, false).map(Some));
    }

    #[test]
    fn a_command_locks_the_private_directory_of_its_output() {
        let dir = tempfile::tempdir().unwrap();
        let out = dir.path().join("out");
        // Nothing stored: the commands on a stored split take no lock and make no directory.
        assert!(for_command(&out, true, false).unwrap().is_none());
        assert!(!out.exists());
        // `prove` makes the directory and holds it; `prove-leaf` and `aggregate` then wait.
        let proving = for_command(&out, false, true).unwrap().unwrap();
        assert!(out.join("private").join(RUN_LOCK).is_file());
        assert!(for_command(&out, true, false).is_err());
        assert!(for_command(&out, false, false).is_err());
        drop(proving);
        // Two `prove-leaf` share the directory; `aggregate` and `prove` do not get in.
        let leaves = once_free(|| for_command(&out, true, false));
        let more = for_command(&out, true, false).unwrap().unwrap();
        assert!(for_command(&out, false, false).is_err());
        assert!(for_command(&out, false, true).is_err());
        drop((leaves, more));
    }

    /// The lock decision of a card's worker: it works under the lock of the `prove` that
    /// started it and holds the directory alone, and under nobody else's.
    #[test]
    fn a_card_worker_works_under_the_lock_of_the_prove_that_started_it() {
        let dir = tempfile::tempdir().unwrap();
        let out = dir.path().join("out");
        // Nothing stored: no lock, as for `prove-leaf`, whatever the worker was told.
        assert!(for_worker(&out, true).unwrap().is_none());
        assert!(!out.exists());

        // A `prove` holds the directory alone, and this process knows that it does.
        let proving = for_command(&out, false, true).unwrap().unwrap();
        assert!(holds_out_alone());
        // Its own worker goes on, with no lock of its own: nothing is added to the file.
        assert!(for_worker(&out, true).unwrap().is_none());
        // A worker of anybody else is refused, like a `prove-leaf` run by hand,
        let refused = for_worker(&out, false).unwrap_err();
        assert_eq!(
            crate::advice::kind_of(&refused),
            crate::advice::Kind::Locked
        );
        assert!(refused.to_string().contains(RUN_LOCK), "{refused}");
        assert!(for_command(&out, true, false).is_err());
        // and the directory is still held alone against every other command, also while a
        // worker is at work under it.
        assert!(for_command(&out, false, false).is_err());
        assert!(for_command(&out, false, true).is_err());
        drop(proving);

        // Nobody holds it alone: the worker shares it like every `prove-leaf`, whatever it
        // was told, and what wants the directory alone waits for it.
        for told in [false, true] {
            let worker = once_free(|| for_worker(&out, told));
            let beside = for_command(&out, true, false).unwrap().unwrap();
            assert!(for_command(&out, false, false).is_err());
            assert!(for_command(&out, false, true).is_err());
            drop((worker, beside));
        }

        // An `aggregate` holds it alone, and did not start this worker.
        let other = once_free(|| for_command(&out, false, false));
        assert!(for_worker(&out, false).is_err());
        drop(other);
    }

    #[test]
    fn a_leaf_is_held_by_one_run_at_a_time() {
        let dir = tempfile::tempdir().unwrap();
        let held = leaf_lock(dir.path()).unwrap().unwrap();
        assert!(leaf_lock(dir.path()).unwrap().is_none());
        drop(held);
        once_free(|| leaf_lock(dir.path()));
    }

    #[test]
    fn a_file_is_written_whole_under_a_name_of_this_process() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("root.v3");
        let tmp = temporary(&path);
        assert_ne!(tmp, path.with_extension("tmp"));
        assert!(tmp
            .to_string_lossy()
            .ends_with(&std::process::id().to_string()));
        write_whole(&path, b"one").unwrap();
        write_whole(&path, b"two").unwrap();
        assert_eq!(std::fs::read(&path).unwrap(), b"two");
        assert!(!tmp.exists());
        assert_eq!(std::fs::read_dir(dir.path()).unwrap().count(), 1);
    }
}
