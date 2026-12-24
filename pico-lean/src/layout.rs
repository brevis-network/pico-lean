//! The two output directories of `prove`. Only `public/` is ever handed to a verifier.

use std::path::{Path, PathBuf};

use anyhow::{Context, Result};

pub const PROOF: &str = "proof.bin";
pub const GROTH16_PROOF: &str = "proof.data";
pub const PLONK_PROOF: &str = "proof.plonk";
pub const BUNDLE: &str = "bundle.bin";
pub const COMMITTED: &str = "committed.bin";
pub const STATEMENT_JSON: &str = "statement.json";
/// Every file `public/` ever holds.
pub const PUBLIC_FILES: [&str; 6] = [
    PROOF,
    BUNDLE,
    GROTH16_PROOF,
    PLONK_PROOF,
    COMMITTED,
    STATEMENT_JSON,
];
/// The start of the name of a wrap's staging directory under `private/`: it holds the proof the
/// wrap hides, in gnark's input files.
pub const WRAP_STAGING: &str = "wrap-";

pub struct Layout {
    pub public: PathBuf,
    pub private: PathBuf,
}

/// The private directory beside a run's `public/`.
pub fn private_beside(public: &Path) -> PathBuf {
    public.with_file_name("private")
}

impl Layout {
    pub fn new(out: &Path) -> Self {
        Self {
            public: out.join("public"),
            private: out.join("private"),
        }
    }

    /// Create both directories, `private/` readable by the owner only. Stale public files from an
    /// earlier run are removed first, so a failed run never leaves an old proof looking current,
    /// and so is a wrap staging directory that a killed run left behind.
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
        for entry in std::fs::read_dir(&self.private)? {
            let entry = entry?;
            let stale = entry
                .file_name()
                .to_string_lossy()
                .starts_with(WRAP_STAGING);
            if stale && entry.file_type()?.is_dir() {
                std::fs::remove_dir_all(entry.path())?;
            }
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
        // A killed wrap leaves its staging directory, with the proof in it.
        std::fs::create_dir(l.private("wrap-AbCd12")).unwrap();
        std::fs::write(l.private("wrap-AbCd12/wrap_groth16_witness.json"), b"x").unwrap();
        std::fs::write(l.private("wrap-notes.txt"), b"x").unwrap();
        l.create().unwrap();
        assert!(PUBLIC_FILES.iter().all(|name| !l.public(name).exists()));
        assert!(l.private("export.ndjson").exists());
        assert!(!l.private("wrap-AbCd12").exists() && l.private("wrap-notes.txt").exists());
        assert_eq!(private_beside(&l.public), l.private);
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let mode = std::fs::metadata(&l.private).unwrap().permissions().mode() & 0o777;
            assert_eq!(mode, 0o700);
        }
    }
}
