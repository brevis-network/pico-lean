//! One `pico-lean` at a time on an output directory.
//!
//! `prove` and `aggregate` hold the directory's lock alone for as long as they run. `prove-leaf`
//! shares it with other `prove-leaf` runs and holds the lock of the leaf it is proving alone, so
//! leaves can be proved side by side, by two sets of cards for one, and no leaf twice at once.
//! The locks are the operating system's, on files under `private/`: they go when the process
//! ends, however it ends, and the files stay.
//!
//! A file written here is written whole or not at all, under a temporary name of the writing
//! process's own.

use std::{
    fs::{File, TryLockError},
    path::{Path, PathBuf},
};

use anyhow::{Context, Result};

/// The lock of an output directory, in its `private/`.
pub const RUN_LOCK: &str = "run.lock";
/// The lock of one leaf, in the leaf's directory.
pub const LEAF_LOCK: &str = "root.lock";

/// A lock, held until the value is dropped.
#[derive(Debug)]
pub struct Lock {
    _file: File,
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
    match taken {
        Ok(()) => {}
        Err(TryLockError::WouldBlock) => return Ok(None),
        // A file system without locks: the run goes on unprotected, and says so.
        Err(TryLockError::Error(e)) => eprintln!(
            "WARNING: `{}` cannot be locked ({e}): nothing keeps a second pico-lean from working \
             on this directory at the same time",
            path.display()
        ),
    }
    Ok(Some(Lock { _file: file }))
}

/// The lock of the output directory whose `private/` is `private`: alone, or `shared`. The
/// error names the file another run holds.
pub fn run_lock(private: &Path, shared: bool) -> Result<Lock> {
    let path = private.join(RUN_LOCK);
    match take(&path, shared)? {
        Some(lock) => Ok(lock),
        None => Err(crate::advice::Kind::Locked.of(anyhow::anyhow!(
            "another pico-lean is working on this output directory (it holds `{}`): wait for \
             it to end, or give another --out. Nothing was changed",
            path.display()
        ))),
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
            run_lock(private, true).unwrap(),
            run_lock(private, true).unwrap(),
        );
        assert!(run_lock(private, false).is_err());
        drop((one, two));
        run_lock(private, false).unwrap();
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
        let leaves = for_command(&out, true, false).unwrap().unwrap();
        let more = for_command(&out, true, false).unwrap().unwrap();
        assert!(for_command(&out, false, false).is_err());
        assert!(for_command(&out, false, true).is_err());
        drop((leaves, more));
    }

    #[test]
    fn a_leaf_is_held_by_one_run_at_a_time() {
        let dir = tempfile::tempdir().unwrap();
        let held = leaf_lock(dir.path()).unwrap().unwrap();
        assert!(leaf_lock(dir.path()).unwrap().is_none());
        drop(held);
        assert!(leaf_lock(dir.path()).unwrap().is_some());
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
