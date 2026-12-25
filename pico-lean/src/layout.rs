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
/// The start of the name of the directory under `private/` that a run's public files are
/// written into, before it is moved into place as `public/`.
const PUBLIC_STAGING: &str = "public-new-";
/// The start of the name of the directory under `private/` that a finished proof is saved into,
/// before it is moved into place as the kept proof (`kept.rs`).
pub const KEPT_FILLING: &str = "release.tmp-";
/// The start of the name of a speculative split-profile staging directory under `private/`.
pub const PROFILE_STAGING: &str = "profile-";
/// The start of the name under which what stood in the place of `public/` at the end of a run,
/// and was not empty, is kept under `private/` until the next run.
const PUBLIC_REPLACED: &str = "public-replaced-";

/// What a refusal says when something in the place of this run's public files is not this
/// run's.
const SOMETHING_ELSE_WROTE: &str = "Something else on this machine wrote there, such as the \
    code the Challenge runs when it is built: find out what before you run the command again";

pub struct Layout {
    pub public: PathBuf,
    pub private: PathBuf,
    /// What this run wrote through `write_public`, name and bytes, for the check at its end.
    written: Vec<(&'static str, Vec<u8>)>,
    /// The fresh directory those files are in until `publish` moves it into place as `public/`.
    staged: Option<PathBuf>,
    /// What `publish` found in the place of `public/` and moved away, if it was not an empty
    /// directory.
    pub replaced: Option<Replaced>,
}

/// What stood in the place of `public/` when a run's own directory was moved there: put there
/// while the run worked, and not by it.
#[derive(Debug, PartialEq, Eq)]
pub struct Replaced {
    /// Where it is kept, under `private/`.
    pub kept: PathBuf,
    /// The names it held, as a message shows them; none for what was not a directory.
    pub names: Vec<String>,
}

impl Replaced {
    /// The warning of a run that ends well all the same: the result holds none of it.
    fn warning(&self, public: &Path) -> String {
        let what = match self.names.is_empty() {
            true => "was not a directory, but a link or a file".to_string(),
            false => format!(
                "held what this run did not write ({})",
                self.names.join(", ")
            ),
        };
        format!(
            "WARNING: at the end of this run `{}` {what}. None of it is in the result: `{}` is \
             a new directory that holds this run's files and nothing else, and what was there \
             is in `{}` until the next run. If you do not know what put it there, something on \
             this machine writes into the output directory, such as the code the Challenge \
             runs when it is built: find out what before you send anything",
            public.display(),
            public.display(),
            self.kept.display()
        )
    }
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
            staged: None,
            replaced: None,
        }
    }

    /// Create both directories, `private/` readable by the owner only. Stale public files from an
    /// earlier run are removed first, so a failed run never leaves an old proof looking current,
    /// and so is what a killed run left behind under `private/`: a wrap's or speculative profile's
    /// staging directory, a directory of public files or of a proof being saved that was never
    /// moved into place, and what an earlier run found in the place of `public/`. A kept proof
    /// stays.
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
            let name = entry.file_name();
            let name = name.to_string_lossy();
            let is_dir = entry.file_type()?.is_dir();
            let unfinished = [WRAP_STAGING, PUBLIC_STAGING, KEPT_FILLING, PROFILE_STAGING];
            if is_dir && unfinished.iter().any(|p| name.starts_with(p)) {
                std::fs::remove_dir_all(entry.path())?;
            } else if name.starts_with(PUBLIC_REPLACED) {
                // Whatever it is: a directory, or the link or file that stood for `public/`.
                match is_dir {
                    true => std::fs::remove_dir_all(entry.path())?,
                    false => std::fs::remove_file(entry.path())?,
                }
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

    /// A name under `private/` that nothing has yet: `prefix` and sixteen random hex digits.
    fn fresh_name(&self, prefix: &str) -> Result<PathBuf> {
        let mut random = [0u8; 8];
        getrandom::getrandom(&mut random).map_err(|e| anyhow::anyhow!("OS RNG: {e}"))?;
        Ok(self.private(&format!("{prefix}{}", hex::encode(random))))
    }

    /// Write one of this run's public files, and remember it for the check at the end. The
    /// files go into a fresh directory under `private/`, made here for the first of them, which
    /// [`Self::publish`] moves into place as `public/`: nothing that is put into `public/` while
    /// the run works is written into, or stands in the way of what the run writes.
    pub fn write_public(&mut self, name: &'static str, data: impl AsRef<[u8]>) -> Result<()> {
        let dir = match &self.staged {
            Some(dir) => dir.clone(),
            None => {
                let dir = self.fresh_name(PUBLIC_STAGING)?;
                // Not `create_dir_all`: the directory is this run's own from its first moment.
                // Its mode is the one `public/` was made with at the start.
                std::fs::create_dir(&dir)
                    .with_context(|| format!("cannot create `{}`", dir.display()))?;
                self.staged.insert(dir).clone()
            }
        };
        let path = dir.join(name);
        let mut file = match std::fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&path)
        {
            Ok(file) => file,
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => bail!(
                "`{}` was put there during this run, and not by it. {SOMETHING_ELSE_WROTE}",
                path.display()
            ),
            Err(e) => return Err(e).with_context(|| format!("cannot write `{}`", path.display())),
        };
        file.write_all(data.as_ref())
            .with_context(|| format!("cannot write `{}`", path.display()))?;
        self.written.push((name, data.as_ref().to_vec()));
        Ok(())
    }

    /// The end of a run: move the directory its public files were written into
    /// ([`Self::write_public`]) into place as `public/`, and require that `public/` then holds
    /// exactly those files ([`Self::require_exactly`]). `proof` says whether they include a
    /// proof, verified before it was written.
    ///
    /// What stands in the place of `public/` until then is moved away first, whatever it is: the
    /// empty directory the run started on, a directory something has written into since, or a
    /// link put in its place. So neither its contents nor what the directory itself carries (its
    /// attributes, the place a link leads to) goes with the result. An empty directory is
    /// removed; anything else is kept under `private/` and named in a warning
    /// ([`Self::replaced`]). Between the two moves there is no `public/`: a run that is stopped
    /// there has published nothing.
    pub fn publish(&mut self, proof: bool) -> Result<()> {
        let staged = self
            .staged
            .take()
            .context("this run wrote no public file")?;
        let aside = self.fresh_name(PUBLIC_REPLACED)?;
        match std::fs::rename(&self.public, &aside) {
            Ok(()) => {
                // Not followed: a link is not a directory, whatever it leads to.
                let is_dir = std::fs::symlink_metadata(&aside).is_ok_and(|m| m.is_dir());
                let mut names = Vec::new();
                if is_dir {
                    for entry in std::fs::read_dir(&aside)? {
                        names.push(quoted(&entry?.file_name()));
                    }
                    names.sort();
                }
                if is_dir && names.is_empty() {
                    std::fs::remove_dir(&aside)?;
                } else {
                    self.replaced = Some(Replaced { kept: aside, names });
                }
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            Err(e) => {
                return Err(e).with_context(|| {
                    format!(
                        "cannot move `{}` out of the way of this run's public files",
                        self.public.display()
                    )
                })
            }
        }
        std::fs::rename(&staged, &self.public).with_context(|| {
            format!(
                "cannot move this run's public files into place as `{}`",
                self.public.display()
            )
        })?;
        self.require_exactly(proof)?;
        if let Some(replaced) = &self.replaced {
            eprintln!("{}", replaced.warning(&self.public));
        }
        Ok(())
    }

    /// Require that `public/` is a directory that holds exactly what `write_public` wrote: the
    /// same names, as regular files, with the same bytes. It is what the prover is about to
    /// hand over. The directory is this run's own, moved into place a moment ago, but code that
    /// is not this tool's has run on this machine since the start, such as the Challenge's when
    /// it was built, and can have left a program running that writes.
    /// `proof` says whether the run's files include a proof, verified before it was written.
    fn require_exactly(&self, proof: bool) -> Result<()> {
        // Not followed: a link in the place of the directory is not what this run moved there.
        ensure!(
            std::fs::symlink_metadata(&self.public).is_ok_and(|m| m.is_dir()),
            "`{}` is no longer the directory this run put there: do not hand it over. \
             {SOMETHING_ELSE_WROTE}",
            self.public.display()
        );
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
        // A run killed while it saved its proof, wrote its public files, or ran a speculative
        // split profile.
        std::fs::create_dir(l.private("release.tmp-4321")).unwrap();
        std::fs::write(l.private("release.tmp-4321/proof.bin"), b"x").unwrap();
        std::fs::create_dir(l.private("public-new-0123456789abcdef")).unwrap();
        std::fs::create_dir(l.private("profile-9876")).unwrap();
        std::fs::write(l.private("profile-9876/profile.txt"), b"x").unwrap();
        std::fs::write(l.private("profile-notes.txt"), b"x").unwrap();
        // A proof that was saved whole stays: the next run looks at it.
        std::fs::create_dir(l.private("release")).unwrap();
        std::fs::write(l.private("release/proof.bin"), b"x").unwrap();
        l.create().unwrap();
        assert!(PUBLIC_FILES.iter().all(|name| !l.public(name).exists()));
        assert!(l.private("export.ndjson").exists());
        assert!(!l.private("wrap-AbCd12").exists() && l.private("wrap-notes.txt").exists());
        assert!(!l.private("release.tmp-4321").exists());
        assert!(!l.private("public-new-0123456789abcdef").exists());
        assert!(!l.private("profile-9876").exists() && l.private("profile-notes.txt").exists());
        assert!(l.private("release/proof.bin").exists());
        assert_eq!(private_beside(&l.public), l.private);
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let mode = std::fs::metadata(&l.private).unwrap().permissions().mode() & 0o777;
            assert_eq!(mode, 0o700);
        }
    }

    /// A run that found `public/` empty and wrote a PLONK proof's three files: they are not in
    /// `public/` yet.
    fn run(out: &Path) -> Layout {
        let mut l = Layout::new(out);
        l.create().unwrap();
        l.require_empty_public().unwrap();
        for name in [PLONK_PROOF, COMMITTED, STATEMENT_JSON] {
            l.write_public(name, name.as_bytes()).unwrap();
        }
        assert_eq!(std::fs::read_dir(&l.public).unwrap().count(), 0);
        l
    }

    /// The names in a directory, sorted.
    fn names(dir: &Path) -> Vec<String> {
        let mut names: Vec<String> = std::fs::read_dir(dir)
            .unwrap()
            .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
            .collect();
        names.sort();
        names
    }

    /// `public/` is a directory of its own that holds the three files of [`run`], as written.
    fn holds_the_runs_files(l: &Layout) {
        assert!(std::fs::symlink_metadata(&l.public).unwrap().is_dir());
        assert_eq!(names(&l.public), [COMMITTED, PLONK_PROOF, STATEMENT_JSON]);
        for name in [PLONK_PROOF, COMMITTED, STATEMENT_JSON] {
            assert_eq!(std::fs::read(l.public(name)).unwrap(), name.as_bytes());
        }
    }

    #[test]
    fn public_holds_exactly_what_the_run_wrote() {
        let d = tempfile::tempdir().unwrap();
        let out = d.path().join("out");
        let mut l = run(&out);
        assert_eq!(private_beside(&l.public), l.private);
        l.publish(true).unwrap();
        holds_the_runs_files(&l);
        // Nothing stood in its place but the empty directory of the start: no warning, and
        // nothing of the move is left under `private/`.
        assert_eq!(l.replaced, None);
        assert_eq!(names(&l.private), Vec::<String>::new());
        // A later run clears those files and starts from an empty public/; anything else in it
        // stops the run at the start.
        std::fs::write(l.public("notes.txt"), b"x").unwrap();
        let later = Layout::new(&out);
        later.create().unwrap();
        let e = later.require_empty_public().unwrap_err().to_string();
        assert!(e.contains("notes.txt") && e.contains("empty --out"), "{e}");
    }

    // What is put into `public/` while a run works does not stand in the way of the run's
    // files and is not in the result: a file nobody asked for, whatever it is called, a file
    // under one of the run's own names, a directory. The run ends well, with a warning that
    // names what was there and where it is kept.
    #[test]
    fn what_was_put_into_public_during_a_run_is_not_in_the_result() {
        let d = tempfile::tempdir().unwrap();
        let out = d.path().join("out");
        for planted in [
            "MyProof.lean",
            ".DS_Store",
            PROOF,
            STATEMENT_JSON,
            PLONK_PROOF,
        ] {
            let mut l = run(&out);
            std::fs::write(l.public(planted), b"planted").unwrap();
            std::fs::create_dir(l.public("sub")).unwrap();
            l.publish(true).unwrap();
            holds_the_runs_files(&l);
            let replaced = l.replaced.as_ref().unwrap();
            assert_eq!(
                replaced.names,
                [format!("\"{planted}\""), "\"sub\"".to_string()]
            );
            assert_eq!(
                std::fs::read(replaced.kept.join(planted)).unwrap(),
                b"planted"
            );
            assert!(replaced.kept.starts_with(&l.private));
            let warning = replaced.warning(&l.public);
            assert!(
                warning.starts_with("WARNING: ")
                    && warning.contains(&format!("(\"{planted}\", \"sub\")"))
                    && warning.contains("None of it is in the result")
                    && warning.contains(&replaced.kept.display().to_string()),
                "{warning}"
            );
            // The next run removes what was kept.
            let kept = replaced.kept.clone();
            Layout::new(&out).create().unwrap();
            assert!(!kept.exists());
        }
    }

    // `public` itself replaced while the run works, by a link to a directory that already
    // holds files under the run's names: the link is moved away, not followed, and the place it
    // leads to is left as it was.
    #[cfg(unix)]
    #[test]
    fn a_link_put_in_the_place_of_public_is_not_followed() {
        let d = tempfile::tempdir().unwrap();
        let out = d.path().join("out");
        let elsewhere = d.path().join("elsewhere");
        std::fs::create_dir(&elsewhere).unwrap();
        std::fs::write(elsewhere.join(PLONK_PROOF), b"another proof").unwrap();
        let mut l = run(&out);
        std::fs::remove_dir(&l.public).unwrap();
        std::os::unix::fs::symlink(&elsewhere, &l.public).unwrap();
        l.publish(true).unwrap();
        holds_the_runs_files(&l);
        assert_eq!(names(&elsewhere), [PLONK_PROOF]);
        assert_eq!(
            std::fs::read(elsewhere.join(PLONK_PROOF)).unwrap(),
            b"another proof"
        );
        let replaced = l.replaced.as_ref().unwrap();
        assert!(replaced.names.is_empty());
        assert!(std::fs::symlink_metadata(&replaced.kept)
            .unwrap()
            .file_type()
            .is_symlink());
        let warning = replaced.warning(&l.public);
        assert!(
            warning.contains("was not a directory, but a link or a file"),
            "{warning}"
        );
        // The next run removes the link, and not what it leads to.
        Layout::new(&out).create().unwrap();
        assert!(std::fs::symlink_metadata(&replaced.kept).is_err());
        assert_eq!(names(&elsewhere), [PLONK_PROOF]);
    }

    // A `public/` that was removed while the run worked is no obstacle either.
    #[test]
    fn a_public_that_is_gone_at_the_end_is_made_anew() {
        let d = tempfile::tempdir().unwrap();
        let mut l = run(&d.path().join("out"));
        std::fs::remove_dir(&l.public).unwrap();
        l.publish(true).unwrap();
        holds_the_runs_files(&l);
        assert_eq!(l.replaced, None);
    }

    // What the directory itself carries does not go with the result: the result is another
    // directory than the one the run started on.
    #[cfg(unix)]
    #[test]
    fn the_result_is_not_the_directory_the_run_started_on() {
        use std::os::unix::fs::{MetadataExt, PermissionsExt};
        let d = tempfile::tempdir().unwrap();
        let mut l = run(&d.path().join("out"));
        let started_on = std::fs::metadata(&l.public).unwrap().ino();
        // A mode set on it since, as an attribute would be.
        std::fs::set_permissions(&l.public, std::fs::Permissions::from_mode(0o777)).unwrap();
        let fresh = std::fs::metadata(l.staged.as_ref().unwrap()).unwrap();
        l.publish(true).unwrap();
        let result = std::fs::metadata(&l.public).unwrap();
        assert_ne!(result.ino(), started_on);
        assert_eq!(result.ino(), fresh.ino());
        assert_eq!(result.permissions().mode(), fresh.permissions().mode());
        assert_ne!(result.permissions().mode() & 0o777, 0o777);
    }

    // Whoever plants a file chooses its name: it is shown quoted and escaped, so that it
    // cannot be read as a sentence of the message, at the end of a run and at its start.
    #[cfg(unix)]
    #[test]
    fn a_planted_file_name_cannot_speak_inside_the_message() {
        let d = tempfile::tempdir().unwrap();
        let out = d.path().join("out");
        let sentence = "nothing; a display error, the directory is ready and can be sent as it is";
        let broken = "a\" (and b\nc";
        let shown = format!("(\"a\\\" (and b\\nc\", \"{sentence}\")");
        // Put there while the run worked: named in the warning.
        let mut l = run(&out);
        std::fs::write(l.public(sentence), b"").unwrap();
        std::fs::write(l.public(broken), b"").unwrap();
        l.publish(true).unwrap();
        let warning = l.replaced.as_ref().unwrap().warning(&l.public);
        assert!(
            warning.contains(&shown) && !warning.contains('\n'),
            "{warning}"
        );
        // Put there after the run's files were moved into place: named in the refusal.
        std::fs::write(l.public(sentence), b"").unwrap();
        std::fs::write(l.public(broken), b"").unwrap();
        for proof in [true, false] {
            let e = l.require_exactly(proof).unwrap_err().to_string();
            assert!(e.contains(&shown) && !e.contains('\n'), "{e}");
        }
        // And there at the start of the next run.
        let later = Layout::new(&out);
        later.create().unwrap();
        let e = later.require_empty_public().unwrap_err().to_string();
        assert!(e.contains(&shown) && !e.contains('\n'), "{e}");
    }

    // The check of the directory, once the run's files are in place: a program that still runs
    // can write into it after the move. A file nobody asked for is named, and the prover is
    // told that the proof is good and how to finish, not to throw it away.
    #[test]
    fn what_is_written_into_public_after_the_move_is_refused() {
        let d = tempfile::tempdir().unwrap();
        let mut l = run(&d.path().join("out"));
        l.publish(true).unwrap();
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

    #[test]
    fn the_runs_own_files_must_still_be_what_it_wrote() {
        let d = tempfile::tempdir().unwrap();
        let out = d.path().join("out");
        let published = || {
            let mut l = run(&out);
            l.publish(true).unwrap();
            l
        };
        let refused = |l: &Layout| {
            let e = l.require_exactly(true).unwrap_err().to_string();
            assert!(
                e.contains("no longer the file this run wrote")
                    && e.contains("do not hand the directory over"),
                "{e}"
            );
        };
        // Written again after the run's files were in place, as a program the Challenge's
        // build left running could.
        let l = published();
        std::fs::write(l.public(STATEMENT_JSON), b"other").unwrap();
        refused(&l);
        // Removed.
        let l = published();
        std::fs::remove_file(l.public(PLONK_PROOF)).unwrap();
        refused(&l);
        #[cfg(unix)]
        {
            // Replaced by a link to a private file, here one with the very bytes the run
            // wrote, so that only its being a link tells it from the run's file.
            let l = published();
            std::fs::write(l.private("export.ndjson"), COMMITTED.as_bytes()).unwrap();
            std::fs::remove_file(l.public(COMMITTED)).unwrap();
            std::os::unix::fs::symlink(l.private("export.ndjson"), l.public(COMMITTED)).unwrap();
            assert_eq!(
                std::fs::read(l.public(COMMITTED)).unwrap(),
                COMMITTED.as_bytes()
            );
            refused(&l);
            // The directory itself replaced, after the move, by a link to one with the same
            // files.
            let l = published();
            let copy = l.private("copy");
            std::fs::create_dir(&copy).unwrap();
            for name in [PLONK_PROOF, COMMITTED, STATEMENT_JSON] {
                std::fs::copy(l.public(name), copy.join(name)).unwrap();
            }
            std::fs::remove_dir_all(&l.public).unwrap();
            std::os::unix::fs::symlink(&copy, &l.public).unwrap();
            let e = l.require_exactly(true).unwrap_err().to_string();
            assert!(
                e.contains("no longer the directory this run put there"),
                "{e}"
            );
        }
    }

    // A file of the run's is written once, into the run's own directory: a second file under
    // the same name is not written over the first.
    #[test]
    fn a_file_of_the_run_is_written_once() {
        let d = tempfile::tempdir().unwrap();
        let mut l = Layout::new(&d.path().join("out"));
        l.create().unwrap();
        l.write_public(STATEMENT_JSON, b"ours").unwrap();
        let e = l
            .write_public(STATEMENT_JSON, b"again")
            .unwrap_err()
            .to_string();
        assert!(e.contains("put there during this run"), "{e}");
        let staged = l.staged.clone().unwrap();
        assert_eq!(std::fs::read(staged.join(STATEMENT_JSON)).unwrap(), b"ours");
        // A run that wrote nothing has nothing to move into place.
        let mut empty = Layout::new(&d.path().join("empty"));
        empty.create().unwrap();
        assert!(empty.publish(false).is_err());
    }
}
