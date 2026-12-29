//! What keeps private data on the prover's machine: refusing the debug switches that dump witness
//! data, and routing the guest's stdout/stderr into the private log instead of the terminal.

use std::{ffi::OsString, fs::File, io::Write, os::fd::AsRawFd, path::Path};

use anyhow::{bail, Context, Result};

/// Environment variables under which Pico writes witness data, memory events or per-record
/// digests to disk or stderr. Any variable whose name contains `DUMP` is refused as well.
const REFUSED_ENV_VARS: &[&str] = &[
    "MLE_REC_EMULATE_DUMP",
    "DEBUG_MEMORY_EVENTS",
    "DEBUG_LOCAL_MEMORY",
    "LOG_SYSCALLS",
    "MLE_RECORD_DIGEST",
    "MLE_LEDGER",
    "MLE_LEDGER_DIGESTS",
    "MLE_HEIGHTS",
    "MLE_SPANS",
    "MLE_TRACE_COMPARE",
    "MLE_RECURSION_TRACE_COMPARE",
    "MLE_JIT_DUMP_DIR",
    "CHUNK_SPLIT_DEBUG",
    "BYTE_TRACE_DEBUG",
    "RUST_LOG",
    "RUST_LOGGER",
];

fn is_refused(name: &str) -> bool {
    REFUSED_ENV_VARS.contains(&name) || name.contains("DUMP")
}

/// Refuse to prove when any witness-dumping variable is set, whatever its value.
pub fn refuse_debug_env(vars: impl IntoIterator<Item = (OsString, OsString)>) -> Result<()> {
    let mut found: Vec<String> = vars
        .into_iter()
        .filter_map(|(k, _)| k.into_string().ok())
        .filter(|k| is_refused(k))
        .collect();
    if found.is_empty() {
        return Ok(());
    }
    found.sort();
    bail!(
        "refusing to prove: {} set. These debug switches make Pico write witness data (which can \
         contain the private proof) to disk or the terminal; unset them and retry",
        found.join(", ")
    )
}

/// While alive, file descriptors 1 and 2 point at a private log file; dropping it restores them.
/// The guest's writes reach the host's stdout/stderr unchanged, so this keeps them off the
/// terminal (and out of any captured CI log).
pub struct Redirect {
    saved: [(i32, i32); 2],
}

impl Redirect {
    pub fn to_file(path: &Path) -> Result<Self> {
        let file =
            File::create(path).with_context(|| format!("cannot create `{}`", path.display()))?;
        std::io::stdout().flush().ok();
        std::io::stderr().flush().ok();
        let mut saved = [(1, -1), (2, -1)];
        for (fd, copy) in &mut saved {
            // SAFETY: plain fd duplication; failures are checked.
            let dup = unsafe { libc::dup(*fd) };
            if dup < 0 || unsafe { libc::dup2(file.as_raw_fd(), *fd) } < 0 {
                bail!(
                    "cannot redirect fd {fd}: {}",
                    std::io::Error::last_os_error()
                );
            }
            *copy = dup;
        }
        Ok(Self { saved })
    }
}

impl Drop for Redirect {
    fn drop(&mut self) {
        std::io::stdout().flush().ok();
        std::io::stderr().flush().ok();
        for (fd, copy) in self.saved {
            if copy >= 0 {
                // SAFETY: restores the descriptor saved in `to_file`.
                unsafe {
                    libc::dup2(copy, fd);
                    libc::close(copy);
                }
            }
        }
    }
}

/// The terminal's stderr, kept across a [`Redirect`]: progress lines of a long run go here
/// while the guest's and Pico's own output go to a private log. Take it before redirecting.
pub struct Terminal(File);

impl Terminal {
    pub fn stderr() -> Result<Self> {
        use std::os::fd::FromRawFd;
        std::io::stderr().flush().ok();
        // SAFETY: plain fd duplication; the copy is owned by the returned file.
        let dup = unsafe { libc::dup(2) };
        if dup < 0 {
            bail!("cannot keep stderr: {}", std::io::Error::last_os_error());
        }
        Ok(Self(unsafe { File::from_raw_fd(dup) }))
    }

    /// One line. Callers pass nothing private: no declaration name, no source text. The units
    /// in the name of a leaf's directory are left out ([`crate::leaf::without_units`]).
    pub fn line(&self, text: &str) {
        let _ = writeln!(&self.0, "{}", crate::leaf::without_units(text));
    }
}

/// Raise the soft open-file limit toward the hard one. `leanexport` keeps every imported
/// `.olean` open, and a Mathlib-sized environment is >10k modules: the usual soft limits
/// (1024 on Linux, 256 on macOS) make it fail with "failed to read file".
pub fn raise_open_file_limit() {
    // macOS rejects values above kern.maxfilesperproc even when the hard limit is unlimited.
    const WANT: libc::rlim_t = 1 << 20;
    unsafe {
        let mut r = std::mem::zeroed::<libc::rlimit>();
        if libc::getrlimit(libc::RLIMIT_NOFILE, &mut r) != 0 || r.rlim_cur >= WANT {
            return;
        }
        let mut want = WANT.min(r.rlim_max);
        while want > r.rlim_cur {
            let n = libc::rlimit {
                rlim_cur: want,
                rlim_max: r.rlim_max,
            };
            if libc::setrlimit(libc::RLIMIT_NOFILE, &n) == 0 {
                return;
            }
            want /= 2;
        }
    }
}

/// Refuses a directory whose contents pico-lean trusts or runs (its cache, the Pico source it
/// builds pico-gnark from) when another user could have put them there: one owned by someone other
/// than you or root, or one writable by everyone.
pub fn check_trusted_dir(dir: &Path) -> Result<()> {
    use std::os::unix::fs::MetadataExt;
    let m = std::fs::metadata(dir).with_context(|| format!("cannot read `{}`", dir.display()))?;
    anyhow::ensure!(m.is_dir(), "`{}` is not a directory", dir.display());
    // SAFETY: geteuid has no preconditions.
    let me = unsafe { libc::geteuid() };
    anyhow::ensure!(
        m.uid() == me || m.uid() == 0,
        "`{}` belongs to another user (uid {}); pico-lean trusts its contents",
        dir.display(),
        m.uid()
    );
    anyhow::ensure!(
        m.mode() & 0o002 == 0,
        "`{}` is writable by every user; pico-lean trusts its contents (chmod o-w)",
        dir.display()
    );
    Ok(())
}

/// Ask the host C allocator to release free trailing heap pages back to the OS at major stage
/// boundaries (after dropping planning/slicing buffers and after dropping `Prover` before spawning
/// `pico-gnark`). Returns whether the allocator reported trimmed pages.
///
/// Under `--features jemalloc`, Rust heap allocations use `tikv-jemallocator` rather than glibc
/// `malloc`, so `malloc_trim` is skipped there.
pub fn trim_host_heap() -> bool {
    #[cfg(all(target_os = "linux", target_env = "gnu", not(feature = "jemalloc")))]
    {
        // SAFETY: `malloc_trim(0)` has no preconditions and returns free glibc heap arenas to Linux.
        unsafe { libc::malloc_trim(0) != 0 }
    }
    #[cfg(not(all(target_os = "linux", target_env = "gnu", not(feature = "jemalloc"))))]
    {
        false
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn vars(names: &[&str]) -> Vec<(OsString, OsString)> {
        names.iter().map(|n| (n.into(), "1".into())).collect()
    }

    #[test]
    fn clean_environment_passes() {
        refuse_debug_env(vars(&["PATH", "HOME", "CHUNK_SIZE"])).unwrap();
    }

    #[test]
    fn every_listed_variable_is_refused() {
        for name in REFUSED_ENV_VARS {
            let err = refuse_debug_env(vars(&["PATH", name]))
                .unwrap_err()
                .to_string();
            assert!(err.contains(name), "{name}: {err}");
        }
    }

    #[test]
    fn any_dump_variable_is_refused_even_when_empty() {
        let e = refuse_debug_env([("MLE_NEW_DUMP_DIR".into(), "".into())]).unwrap_err();
        assert!(e.to_string().contains("MLE_NEW_DUMP_DIR"));
    }

    #[test]
    fn all_offenders_are_named() {
        let e = refuse_debug_env(vars(&["LOG_SYSCALLS", "DEBUG_MEMORY_EVENTS"])).unwrap_err();
        let e = e.to_string();
        assert!(e.contains("DEBUG_MEMORY_EVENTS, LOG_SYSCALLS"), "{e}");
    }

    #[test]
    fn shared_directories_are_not_trusted() {
        use std::os::unix::fs::PermissionsExt;
        let d = tempfile::tempdir().unwrap();
        check_trusted_dir(d.path()).unwrap();
        std::fs::set_permissions(d.path(), std::fs::Permissions::from_mode(0o777)).unwrap();
        let e = check_trusted_dir(d.path()).unwrap_err().to_string();
        assert!(e.contains("writable by every user"), "{e}");
        assert!(check_trusted_dir(&d.path().join("missing")).is_err());
        // Root's own directories are trusted (the toolchain, a system-wide install).
        check_trusted_dir(Path::new("/usr")).unwrap();
    }

    #[test]
    fn trim_host_heap_is_safe_after_large_allocation() {
        let mut buf = vec![42u8; 64 << 20];
        std::hint::black_box(&mut buf);
        drop(buf);
        let _ = trim_host_heap();
    }
}
