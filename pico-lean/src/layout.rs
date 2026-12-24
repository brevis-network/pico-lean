//! The two output directories of `prove`. Only `public/` is ever handed to a verifier.

use std::path::{Path, PathBuf};

use anyhow::{Context, Result};

pub const PROOF: &str = "proof.bin";
pub const GROTH16_PROOF: &str = "proof.data";
pub const BUNDLE: &str = "bundle.bin";
pub const COMMITTED: &str = "committed.bin";
pub const STATEMENT_JSON: &str = "statement.json";
/// In `public/`, the segment proofs; in `private/`, their inputs, and the plan and the proofs of a
/// run that has not finished.
pub const SEGMENTS_DIR: &str = "segments";
/// In `private/`, what `--execute-only` cuts: a dry run leaves an unfinished run's segments alone.
pub const DRY_RUN_SEGMENTS_DIR: &str = "segments-dry-run";
/// Every top-level file `public/` holds in single-proof mode; segmented mode holds `bundle.bin`,
/// `statement.json`, and `segments/<NNNN>/{proof.bin,committed.bin}`.
pub const PUBLIC_FILES: [&str; 5] = [PROOF, BUNDLE, GROTH16_PROOF, COMMITTED, STATEMENT_JSON];

pub struct Layout {
    pub public: PathBuf,
    pub private: PathBuf,
}

impl Layout {
    pub fn new(out: &Path) -> Self {
        Self {
            public: out.join("public"),
            private: out.join("private"),
        }
    }

    /// Create both directories, `private/` readable by the owner only. Stale public files from an
    /// earlier run are removed first, so a failed run never leaves an old proof looking current.
    pub fn create(&self) -> Result<()> {
        for d in [&self.public, &self.private] {
            std::fs::create_dir_all(d)
                .with_context(|| format!("cannot create `{}`", d.display()))?;
        }
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            std::fs::set_permissions(&self.private, std::fs::Permissions::from_mode(0o700))?;
        }
        for f in PUBLIC_FILES {
            let p = self.public.join(f);
            match std::fs::remove_file(&p) {
                Err(e) if e.kind() != std::io::ErrorKind::NotFound => return Err(e.into()),
                _ => {}
            }
        }
        match std::fs::remove_dir_all(self.public.join(SEGMENTS_DIR)) {
            Err(e) if e.kind() != std::io::ErrorKind::NotFound => return Err(e.into()),
            _ => {}
        }
        Ok(())
    }

    pub fn private(&self, name: &str) -> PathBuf {
        self.private.join(name)
    }

    pub fn public(&self, name: &str) -> PathBuf {
        self.public.join(name)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn create_clears_stale_public_files_and_locks_private() {
        let d = tempfile::tempdir().unwrap();
        let l = Layout::new(&d.path().join("out"));
        l.create().unwrap();
        for name in PUBLIC_FILES {
            std::fs::write(l.public(name), b"old").unwrap();
        }
        std::fs::write(l.private("export.ndjson"), b"x").unwrap();
        l.create().unwrap();
        assert!(PUBLIC_FILES.iter().all(|name| !l.public(name).exists()));
        assert!(l.private("export.ndjson").exists());
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let mode = std::fs::metadata(&l.private).unwrap().permissions().mode() & 0o777;
            assert_eq!(mode, 0o700);
        }
    }
}
