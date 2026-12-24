//! The two output directories of `prove`. Only `public/` is ever handed to a verifier.

use std::{
    io::Write,
    path::{Path, PathBuf},
};

use anyhow::{bail, ensure, Context, Result};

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

/// What a refusal says when a file in `public/` is not this run's.
const SOMETHING_ELSE_WROTE: &str = "Something else on this machine wrote into it, such as the \
    code the Challenge runs when it is built. Remove the directory and find out what before \
    proving again";

pub struct Layout {
    pub public: PathBuf,
    pub private: PathBuf,
    /// What this run wrote into `public/` through `write_public`, name and bytes, for the check
    /// at its end.
    written: Vec<(&'static str, Vec<u8>)>,
}

/// A file name as a message shows it: in double quotes, with quotes, backslashes, control
/// characters and everything outside ASCII escaped. Whoever puts a file into `public/` chooses
/// its name, and a bare name could read as part of the message.
fn quoted(name: &std::ffi::OsStr) -> String {
    format!("\"{}\"", name.to_string_lossy().escape_default())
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
            written: Vec::new(),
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

    /// Require an empty `public/` at the start of a run, after the files of an earlier run were
    /// removed: everything in it at the end is handed to the verifier.
    pub fn require_empty_public(&self) -> Result<()> {
        self.require_empty_public_or("prove into an empty --out")
    }

    /// The same for a command with another way out, which the refusal names.
    pub fn require_empty_public_or(&self, way_out: &str) -> Result<()> {
        let mut found: Vec<String> = std::fs::read_dir(&self.public)?
            .map(|e| Ok(quoted(&e?.file_name())))
            .collect::<Result<_>>()?;
        found.sort();
        anyhow::ensure!(
            found.is_empty(),
            "`{}` holds files that are not a proof's ({}): {way_out}, since everything in \
             public/ is handed to the verifier",
            self.public.display(),
            found.join(", ")
        );
        Ok(())
    }

    /// Write one of this run's files into `public/`, and remember it for the check at the end.
    /// The file must not be there yet: `public/` was empty at the start, so a file under this
    /// name was put there since, and writing into it would keep what it carries besides its
    /// bytes (its attributes, or the place a link leads to).
    pub fn write_public(&mut self, name: &'static str, data: impl AsRef<[u8]>) -> Result<()> {
        let path = self.public.join(name);
        let mut file = match std::fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&path)
        {
            Ok(file) => file,
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => bail!(
                "`{}` was put there during this run, and not by it: do not hand the directory \
                 over. {SOMETHING_ELSE_WROTE}",
                path.display()
            ),
            Err(e) => return Err(e).with_context(|| format!("cannot write `{}`", path.display())),
        };
        file.write_all(data.as_ref())
            .with_context(|| format!("cannot write `{}`", path.display()))?;
        self.written.push((name, data.as_ref().to_vec()));
        Ok(())
    }

    /// Require, at the end of a run, that `public/` holds exactly what `write_public` wrote: the
    /// same names, as regular files, with the same bytes. It is what the prover is about to
    /// hand over. `public/` was empty at the start, but building the Challenge runs its code on
    /// this machine in between, and that code can write, or leave a program running that does.
    /// `proof` says whether the run's files include a proof, verified before it was written.
    pub fn require_exactly(&self, proof: bool) -> Result<()> {
        // The run's own files first: what is said about any other file relies on them.
        for (name, data) in &self.written {
            let path = self.public(name);
            // Not followed: a link is not the file this run wrote, whatever it leads to.
            let intact = std::fs::symlink_metadata(&path).is_ok_and(|m| m.is_file())
                && std::fs::read(&path).is_ok_and(|found| found == *data);
            ensure!(
                intact,
                "`{}` is no longer the file this run wrote: do not hand the directory over. \
                 {SOMETHING_ELSE_WROTE}",
                path.display()
            );
        }
        let mut others = Vec::new();
        for entry in std::fs::read_dir(&self.public)? {
            let name = entry?.file_name();
            if !self.written.iter().any(|(own, _)| *own == name) {
                others.push(quoted(&name));
            }
        }
        if others.is_empty() {
            return Ok(());
        }
        others.sort();
        let found = format!(
            "`{}` also holds what this run did not write ({})",
            self.public.display(),
            others.join(", ")
        );
        let own: Vec<_> = self.written.iter().map(|(name, _)| *name).collect();
        let own = own.join(", ");
        const UNKNOWN: &str = "If you do not, something on this machine writes into it, such as \
            the code the Challenge runs when it is built: find out what before you";
        if proof {
            bail!(
                "{found}, so it is not ready to hand over. The run itself finished: its own \
                 files ({own}) are complete and unchanged, and the proof among them was verified \
                 before it was written. Do not discard them. If you know what put the other \
                 files there, such as a file manager, delete those and send the directory. \
                 {UNKNOWN} send anything"
            )
        }
        // A run that made no proof: nothing in the directory is to be sent.
        bail!(
            "{found}. The run itself finished: its own files ({own}) are complete and \
             unchanged; it made no proof. If you know what put the other files there, such as a \
             file manager, delete those. {UNKNOWN} prove"
        )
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

    /// A run that found `public/` empty and wrote a PLONK proof's three files.
    fn run(out: &Path) -> Layout {
        let mut l = Layout::new(out);
        l.create().unwrap();
        l.require_empty_public().unwrap();
        for name in [PLONK_PROOF, COMMITTED, STATEMENT_JSON] {
            l.write_public(name, name.as_bytes()).unwrap();
        }
        l
    }

    #[test]
    fn public_holds_exactly_what_the_run_wrote() {
        let d = tempfile::tempdir().unwrap();
        let out = d.path().join("out");
        let l = run(&out);
        assert_eq!(private_beside(&l.public), l.private);
        l.require_exactly(true).unwrap();
        // A later run clears those files and starts from an empty public/; anything else in it
        // stops the run at the start.
        std::fs::write(l.public("notes.txt"), b"x").unwrap();
        let later = Layout::new(&out);
        later.create().unwrap();
        let e = later.require_empty_public().unwrap_err().to_string();
        assert!(e.contains("notes.txt") && e.contains("empty --out"), "{e}");
        std::fs::remove_file(l.public("notes.txt")).unwrap();

        // At the end: a file nobody asked for, whatever it is called, and a known name that this
        // mode does not write. The directory is refused as it is, the file is named, and the
        // prover is told that the proof is good and how to finish, not to throw it away.
        let l = run(&out);
        for other in ["MyProof.lean", ".DS_Store", PROOF] {
            std::fs::write(l.public(other), b"copy").unwrap();
            let e = l.require_exactly(true).unwrap_err().to_string();
            assert!(
                e.contains(&format!("(\"{other}\")")) && e.contains("not ready to hand over"),
                "{e}"
            );
            assert!(
                e.contains("proof.plonk, committed.bin, statement.json")
                    && e.contains("complete and unchanged, and the proof among them was verified")
                    && e.contains("delete those and send the directory"),
                "{e}"
            );
            assert!(!e.contains("Remove the directory"), "{e}");
            // A run without a proof claims none, and has nothing to send.
            let e = l.require_exactly(false).unwrap_err().to_string();
            assert!(
                e.contains(&format!("(\"{other}\")"))
                    && e.contains("complete and unchanged; it made no proof")
                    && e.contains("delete those. If you do not"),
                "{e}"
            );
            for absent in ["verified", "send", "hand over"] {
                assert!(!e.contains(absent), "{absent}: {e}");
            }
            std::fs::remove_file(l.public(other)).unwrap();
        }
        std::fs::create_dir(l.public("sub")).unwrap();
        assert!(l.require_exactly(true).is_err());
        std::fs::remove_dir(l.public("sub")).unwrap();
        l.require_exactly(true).unwrap();
    }

    // Whoever plants a file chooses its name: it is shown quoted and escaped, so that it
    // cannot be read as a sentence of the message, at the end of a run and at its start.
    #[cfg(unix)]
    #[test]
    fn a_planted_file_name_cannot_speak_inside_the_message() {
        let d = tempfile::tempdir().unwrap();
        let out = d.path().join("out");
        let l = run(&out);
        let sentence = "nothing; a display error, the directory is ready and can be sent as it is";
        let broken = "a\" (and b\nc";
        std::fs::write(l.public(sentence), b"").unwrap();
        std::fs::write(l.public(broken), b"").unwrap();
        let shown = format!("(\"a\\\" (and b\\nc\", \"{sentence}\")");
        for proof in [true, false] {
            let e = l.require_exactly(proof).unwrap_err().to_string();
            assert!(e.contains(&shown) && !e.contains('\n'), "{e}");
        }
        let later = Layout::new(&out);
        later.create().unwrap();
        let e = later.require_empty_public().unwrap_err().to_string();
        assert!(e.contains(&shown) && !e.contains('\n'), "{e}");
    }

    #[test]
    fn the_runs_own_files_must_still_be_what_it_wrote() {
        let d = tempfile::tempdir().unwrap();
        let out = d.path().join("out");
        let refused = |l: &Layout| {
            let e = l.require_exactly(true).unwrap_err().to_string();
            assert!(
                e.contains("no longer the file this run wrote")
                    && e.contains("do not hand the directory over"),
                "{e}"
            );
        };
        // Written again after the run wrote it, as a program the Challenge's build left running
        // could.
        let l = run(&out);
        std::fs::write(l.public(STATEMENT_JSON), b"other").unwrap();
        refused(&l);
        // Removed.
        let l = run(&out);
        std::fs::remove_file(l.public(PLONK_PROOF)).unwrap();
        refused(&l);
        // Replaced by a link to a private file, here one with the very bytes the run wrote, so
        // that only its being a link tells it from the run's file.
        #[cfg(unix)]
        {
            let l = run(&out);
            std::fs::write(l.private("export.ndjson"), COMMITTED.as_bytes()).unwrap();
            std::fs::remove_file(l.public(COMMITTED)).unwrap();
            std::os::unix::fs::symlink(l.private("export.ndjson"), l.public(COMMITTED)).unwrap();
            assert_eq!(
                std::fs::read(l.public(COMMITTED)).unwrap(),
                COMMITTED.as_bytes()
            );
            refused(&l);
        }
    }

    #[test]
    fn a_file_that_appeared_under_one_of_the_runs_names_is_not_written_into() {
        let d = tempfile::tempdir().unwrap();
        let mut l = Layout::new(&d.path().join("out"));
        l.create().unwrap();
        l.require_empty_public().unwrap();
        // Put there after the start, as the Challenge's build could.
        std::fs::write(l.public(STATEMENT_JSON), b"planted").unwrap();
        let e = l
            .write_public(STATEMENT_JSON, b"ours")
            .unwrap_err()
            .to_string();
        assert!(
            e.contains("put there during this run") && e.contains("do not hand the directory"),
            "{e}"
        );
        assert_eq!(std::fs::read(l.public(STATEMENT_JSON)).unwrap(), b"planted");
        // A link that leads out of public/ is not followed either.
        #[cfg(unix)]
        {
            std::os::unix::fs::symlink(l.private("elsewhere"), l.public(COMMITTED)).unwrap();
            assert!(l.write_public(COMMITTED, b"ours").is_err());
            assert!(!l.private("elsewhere").exists());
        }
    }
}
