//! The two output directories of `prove`. `public/` is what is handed to a verifier. Of
//! `private/`, only a proof that a later run moved to `private/earlier/` can be: its directory
//! there holds the files `public/` held.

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
/// The directory under `private/` that keeps the proofs that later runs moved out of
/// `public/`, each in a directory of its own, named for its kind and the time it was moved
/// ([`Layout::keep_earlier`]). No proof there is replaced or removed by this tool.
pub const EARLIER: &str = "earlier";
/// The start of the name of the directory under [`EARLIER`] that such a proof is copied into,
/// before it is given its name.
const EARLIER_FILLING: &str = "new-";

/// The kinds of proof a run leaves in `public/`, each told by its files.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProofKind {
    Compress,
    Groth16,
    Plonk,
}

impl ProofKind {
    pub const ALL: [ProofKind; 3] = [ProofKind::Compress, ProofKind::Groth16, ProofKind::Plonk];

    /// The files `verify` reads for a proof of this kind: where they are all there, and none
    /// is empty, the proof is whole. `statement.json`, which a run writes beside them, is for
    /// the reader: `verify` does not read it, and a proof is whole without it.
    pub fn files(self) -> &'static [&'static str] {
        match self {
            Self::Compress => &[PROOF, BUNDLE, COMMITTED],
            Self::Groth16 => &[GROTH16_PROOF, COMMITTED],
            Self::Plonk => &[PLONK_PROOF, COMMITTED],
        }
    }

    /// The start of the name of a directory under `private/earlier/` that holds a proof of
    /// this kind; the time it was moved there follows.
    pub fn place(self) -> &'static str {
        match self {
            Self::Compress => "compress",
            Self::Groth16 => "groth16",
            Self::Plonk => "plonk",
        }
    }

    /// What a message calls it.
    pub fn name(self) -> &'static str {
        match self {
            Self::Compress => "COMPRESS",
            Self::Groth16 => "Groth16",
            Self::Plonk => "PLONK",
        }
    }
}

/// A proof that a run found in `public/` when it started, released there by an earlier run, and
/// moved under `private/`: the run's own files take the place of `public/`, and the proof is
/// not deleted for them.
#[derive(Debug, PartialEq, Eq)]
pub struct Earlier {
    pub kind: ProofKind,
    /// Where it is now: a directory of its own under `private/earlier/`.
    pub dir: PathBuf,
    /// Its files, as `public/` held them: the ones `verify` reads for its kind, and
    /// `statement.json` if it was there.
    pub files: Vec<&'static str>,
}

impl Earlier {
    /// The line of the run that moved it.
    fn moved(&self, public: &Path) -> String {
        format!(
            "earlier proof: `{}` held a {} proof ({}). It is now in `{}`, with the same files: \
             `pico-lean verify` takes that directory as it took `{}`",
            public.display(),
            self.kind.name(),
            self.files.join(", "),
            self.dir.display(),
            public.display()
        )
    }

    /// What a run that moved it says once more when it ends with an error: `public/` is then
    /// empty, and the proof it held is not lost.
    pub fn after_an_error(&self) -> String {
        format!(
            "the {} proof that `public/` held when this run started is in `{}`",
            self.kind.name(),
            self.dir.display()
        )
    }
}

/// What `public/` holds at the start of a run.
struct Found {
    /// The files this tool writes there, as regular files, in the order of [`PUBLIC_FILES`].
    own: Vec<&'static str>,
    /// Those of them that hold nothing.
    empty: Vec<&'static str>,
    /// Everything else, as a message shows it.
    other: Vec<String>,
}

impl Found {
    /// The proofs among the files. A proof is there if every file `verify` reads for its kind
    /// is ([`ProofKind::files`]), and none of them is empty: `verify` would take it. It is kept
    /// with those files, and with `statement.json` if that is there. A run leaves one proof.
    /// Where somebody put the files of two there, each takes the files of its kind, the ones
    /// they share too.
    ///
    /// Anything less is no finished proof: files of a set with one of them missing or empty,
    /// as a copy that broke off leaves them, are stale like a dry run's.
    fn proofs(&self) -> Vec<(ProofKind, Vec<&'static str>)> {
        let there = |file: &&'static str| self.own.contains(file) && !self.empty.contains(file);
        let beside = self.own.contains(&STATEMENT_JSON).then_some(STATEMENT_JSON);
        ProofKind::ALL
            .into_iter()
            .filter(|kind| kind.files().iter().all(there))
            .map(|kind| (kind, kind.files().iter().copied().chain(beside).collect()))
            .collect()
    }
}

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

/// A name in `dir` that nothing has yet: `prefix` and sixteen random hex digits.
fn fresh_name(dir: &Path, prefix: &str) -> Result<PathBuf> {
    let mut random = [0u8; 8];
    getrandom::getrandom(&mut random).map_err(|e| anyhow::anyhow!("OS RNG: {e}"))?;
    Ok(dir.join(format!("{prefix}{}", hex::encode(random))))
}

/// Whether `name` is one [`fresh_name`] gives the directory a proof is copied into under
/// `private/earlier/`: [`EARLIER_FILLING`] and sixteen hex digits, as `hex::encode` writes them.
fn is_filling(name: &str) -> bool {
    name.strip_prefix(EARLIER_FILLING).is_some_and(|random| {
        random.len() == 16
            && random
                .bytes()
                .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
    })
}

/// Flush a file, or the entries of a directory, to disk. A file system that has no such
/// flush is taken at its word that what was written is there.
fn flush(path: &Path) -> std::io::Result<()> {
    use std::io::ErrorKind::{InvalidInput, Unsupported};
    match std::fs::File::open(path).and_then(|file| file.sync_all()) {
        Err(e) if matches!(e.kind(), InvalidInput | Unsupported) => Ok(()),
        done => done,
    }
}

/// `at` as it stands in the name of a directory: `20261226T101530Z`, the date and the time of
/// day in UTC, to the second. A time before 1970 reads as its start.
fn stamp(at: std::time::SystemTime) -> String {
    let secs = at
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |since| since.as_secs());
    let (days, of_day) = (secs / 86_400, secs % 86_400);
    // The civil date of a day count, in years of twelve months that start with March, so
    // that a leap day is the last day of its year.
    let shifted = days + 719_468;
    let (era, day_of_era) = (shifted / 146_097, shifted % 146_097);
    let year_of_era =
        (day_of_era - day_of_era / 1_460 + day_of_era / 36_524 - day_of_era / 146_096) / 365;
    let day_of_year = day_of_era - (365 * year_of_era + year_of_era / 4 - year_of_era / 100);
    let from_march = (5 * day_of_year + 2) / 153;
    let day = day_of_year - (153 * from_march + 2) / 5 + 1;
    let month = if from_march < 10 {
        from_march + 3
    } else {
        from_march - 9
    };
    let year = year_of_era + era * 400 + u64::from(month <= 2);
    format!(
        "{year:04}{month:02}{day:02}T{:02}{:02}{:02}Z",
        of_day / 3_600,
        of_day % 3_600 / 60,
        of_day % 60
    )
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

    /// Make both directories, `private/` readable by the owner only. Nothing in them is changed.
    pub fn make(&self) -> Result<()> {
        for d in [&self.public, &self.private] {
            std::fs::create_dir_all(d)
                .with_context(|| format!("cannot create `{}`", d.display()))?;
        }
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            std::fs::set_permissions(&self.private, std::fs::Permissions::from_mode(0o700))?;
        }
        Ok(())
    }

    /// What `public/` holds now. Nothing is followed: a link or a directory under the name of
    /// one of this tool's files is not a file this tool wrote.
    fn found_in_public(&self) -> Result<Found> {
        let mut found = Found {
            own: Vec::new(),
            empty: Vec::new(),
            other: Vec::new(),
        };
        let entries = match std::fs::read_dir(&self.public) {
            Ok(entries) => entries,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(found),
            Err(e) => {
                return Err(e).with_context(|| format!("cannot read `{}`", self.public.display()))
            }
        };
        for entry in entries {
            let entry = entry?;
            let name = entry.file_name();
            let own = PUBLIC_FILES.iter().find(|own| name == **own);
            match own {
                Some(own) if entry.file_type()?.is_file() => {
                    found.own.push(*own);
                    if entry.metadata()?.len() == 0 {
                        found.empty.push(*own);
                    }
                }
                Some(_) => found
                    .other
                    .push(format!("{}, which is not a regular file", quoted(&name))),
                None => found.other.push(quoted(&name)),
            }
        }
        found
            .own
            .sort_by_key(|own| PUBLIC_FILES.iter().position(|f| f == own));
        found.other.sort();
        Ok(found)
    }

    /// Before a run changes anything: `public/` holds nothing but what a run of this tool left
    /// there, which [`Self::take_public`] then moves or removes. Anything else refuses the run,
    /// since everything in `public/` is handed to the verifier.
    pub fn require_own_public(&self) -> Result<()> {
        self.require_own_public_or("prove into an empty --out")
    }

    /// The same for a command with another way out, which the refusal names.
    pub fn require_own_public_or(&self, way_out: &str) -> Result<()> {
        self.require_public_apart()?;
        let found = self.found_in_public()?;
        ensure!(
            found.other.is_empty(),
            "`{}` holds files that are not a proof's ({}): {way_out}, since everything in \
             public/ is handed to the verifier. Nothing was changed",
            self.public.display(),
            found.other.join(", ")
        );
        Ok(())
    }

    /// `public/` is not a way into this output's own `private/`. A link in the place of
    /// `public/` is used as the directory it leads to. One that leads under `private/` is
    /// refused: a proof that [`Self::take_public`] keeps there and the files it then removes from
    /// `public/` can be the same files.
    fn require_public_apart(&self) -> Result<()> {
        let (Ok(public), Ok(private)) = (self.public.canonicalize(), self.private.canonicalize())
        else {
            return Ok(());
        };
        ensure!(
            !public.starts_with(&private),
            "`{}` leads into `{}` (it is `{}`), where a run keeps the proof it moves out of \
             public/: put a directory of its own in its place. A proof under `{}` is verified \
             where it is, or from a copy of its directory. Nothing was changed",
            self.public.display(),
            self.private.display(),
            public.display(),
            self.private(EARLIER).display()
        );
        Ok(())
    }

    /// The kinds of proof `public/` holds now, each whole ([`ProofKind::files`]). For the last
    /// line of a run that is refused before it has changed anything there: such a proof is an
    /// earlier run's.
    pub fn proofs_in_public(&self) -> Vec<ProofKind> {
        let found = self.found_in_public();
        found.map_or(Vec::new(), |found| {
            found.proofs().into_iter().map(|(kind, _)| kind).collect()
        })
    }

    /// Start a run on the output directory, as a command does in two steps:
    /// [`Self::clear_leftovers`], then [`Self::take_public`].
    #[cfg(test)]
    pub fn create(&self) -> Result<Vec<Earlier>> {
        self.clear_leftovers()?;
        self.take_public()
    }

    /// The first step of a run on the output directory: make both directories
    /// ([`Self::make`]) and remove what a killed run left behind under `private/`: a wrap's or
    /// speculative profile's staging directory, a directory of public files, of a proof being
    /// saved or of a proof being moved under `private/earlier/` that was never given its name,
    /// and what an earlier run found in the place of `public/`. A kept proof stays.
    ///
    /// Nothing in `public/` is changed here: a run that fails in this step has left the proof
    /// of an earlier run where it was.
    pub fn clear_leftovers(&self) -> Result<()> {
        self.make()?;
        self.require_public_apart()?;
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
        // Under `private/earlier/`, which is its user's: only a name of the form this tool
        // gives an unfinished copy, and nothing else that begins like one.
        if let Ok(entries) = std::fs::read_dir(self.private(EARLIER)) {
            for entry in entries {
                let entry = entry?;
                let filling = is_filling(&entry.file_name().to_string_lossy());
                if filling && entry.file_type()?.is_dir() {
                    std::fs::remove_dir_all(entry.path())?;
                }
            }
        }
        Ok(())
    }

    /// The second step: take `public/` over from the earlier run.
    ///
    /// A proof that `public/` holds is moved to a directory of its own under
    /// `private/earlier/`, with its files, and a line says so: the run's own files will take
    /// the place of `public/`, a failed run never leaves an old proof there looking current,
    /// and the proof is not deleted for either. No proof under `private/earlier/` is replaced or
    /// removed: every one that was moved there stays until its user removes it. Returns the
    /// proofs that were moved: one, as a run leaves it, or none. What else of this tool's
    /// `public/` holds is no finished proof, a dry run's files or what is left of a set, and
    /// is removed.
    ///
    /// Only this tool's own files are touched. What else `public/` holds is refused before, by
    /// [`Self::require_own_public`], and after, by [`Self::require_empty_public`].
    pub fn take_public(&self) -> Result<Vec<Earlier>> {
        let found = self.found_in_public()?;
        // Every proof is in its directory, flushed to disk, before anything is removed from
        // `public/`, and the line that says where is printed before that too: a removal that
        // fails ends the run, and the proof is then already where the line says.
        let mut earlier = Vec::new();
        for (kind, files) in found.proofs() {
            earlier.push(self.keep_earlier(kind, &files)?);
        }
        for earlier in &earlier {
            eprintln!("{}", earlier.moved(&self.public));
        }
        for f in &found.own {
            let p = self.public.join(f);
            match std::fs::remove_file(&p) {
                Err(e) if e.kind() != std::io::ErrorKind::NotFound => {
                    return Err(e).with_context(|| {
                        format!("cannot remove `{}`, which an earlier run left", p.display())
                    })
                }
                _ => {}
            }
        }
        Ok(earlier)
    }

    /// Put the proof `public/` holds, `files`, into a directory of its own under
    /// `private/earlier/`: `<kind>-<time>`, the time being now ([`stamp`]), with a number after
    /// it where a proof of the kind was moved in the same second. The files are copied into a
    /// new directory there and flushed to disk, and the directory is then given that name.
    /// Nothing that is there is replaced, and `public/` is not touched here. A copy, so that
    /// `public/` may be on another file system than `private/`.
    fn keep_earlier(&self, kind: ProofKind, files: &[&'static str]) -> Result<Earlier> {
        let earlier = self.private(EARLIER);
        let filling = fresh_name(&earlier, EARLIER_FILLING)?;
        let fill = || -> Result<PathBuf> {
            crate::leaf::private_dir(&earlier)?;
            // Its own entry too, where it was made a moment ago.
            flush(&self.private)?;
            // With the mode `public/` is made with: the directory is handed over as that one is.
            std::fs::create_dir(&filling)?;
            for name in files {
                let copy = filling.join(name);
                std::fs::copy(self.public(name), &copy)
                    .with_context(|| format!("`{}`", self.public(name).display()))?;
                // The original is removed on the strength of this copy, and a file system
                // may report a full disk only when the copy is flushed.
                flush(&copy).with_context(|| format!("`{}`", copy.display()))?;
            }
            flush(&filling)?;
            // A name that nothing has: one output directory has one run at a time.
            let named = format!("{}-{}", kind.place(), stamp(std::time::SystemTime::now()));
            let mut dir = earlier.join(&named);
            let mut number = 1;
            while std::fs::symlink_metadata(&dir).is_ok() {
                number += 1;
                dir = earlier.join(format!("{named}-{number}"));
            }
            std::fs::rename(&filling, &dir)?;
            flush(&earlier)?;
            Ok(dir)
        };
        match fill() {
            Ok(dir) => Ok(Earlier {
                kind,
                dir,
                files: files.to_vec(),
            }),
            Err(e) => {
                let _ = std::fs::remove_dir_all(&filling);
                Err(e).with_context(|| {
                    format!(
                        "cannot move the {} proof that `{}` holds under `{}`. It is still in \
                         `{}`: nothing there was changed",
                        kind.name(),
                        self.public.display(),
                        earlier.display(),
                        self.public.display()
                    )
                })
            }
        }
    }

    /// Require an empty `public/` at the start of a run, after the files of an earlier run were
    /// moved or removed ([`Self::take_public`]): everything in it at the end is handed to the
    /// verifier.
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

    /// A name under `private/` that nothing has yet.
    fn fresh_name(&self, prefix: &str) -> Result<PathBuf> {
        fresh_name(&self.private, prefix)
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
        // What a dry run left, and a bundle without its proof: no proof is among them.
        let stale = [BUNDLE, COMMITTED, STATEMENT_JSON];
        for name in stale {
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
        // A proof that a killed run was moving out of `public/`, beside one that was moved.
        std::fs::create_dir_all(l.private("earlier/new-0123456789abcdef")).unwrap();
        std::fs::create_dir(l.private("earlier/plonk-20261226T101530Z")).unwrap();
        // And directories whose names only begin like that of an unfinished copy: `earlier/`
        // is its user's, who may have named them.
        let users = [
            "new-theorem",
            "new-0123456789ABCDEF",
            "new-0123456789abcde",
            "new-",
        ];
        for name in users {
            std::fs::create_dir(l.private("earlier").join(name)).unwrap();
        }
        assert!(l.create().unwrap().is_empty());
        assert!(stale.iter().all(|name| !l.public(name).exists()));
        assert!(!l.private("earlier/new-0123456789abcdef").exists());
        assert!(l.private("earlier/plonk-20261226T101530Z").is_dir());
        assert!(users
            .iter()
            .all(|name| l.private("earlier").join(name).is_dir()));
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

    /// The files a run leaves in `public/` with a proof of `kind`: the ones `verify` reads, and
    /// `statement.json`.
    fn files_of(kind: ProofKind) -> Vec<&'static str> {
        let read = kind.files().iter().copied();
        read.chain([STATEMENT_JSON]).collect()
    }

    /// Put a proof of `kind` into `public/`, as a run that released it left it: each file
    /// holds its own name and `mark`.
    fn released(l: &Layout, kind: ProofKind, mark: &str) {
        l.make().unwrap();
        for name in files_of(kind) {
            std::fs::write(l.public(name), format!("{name} {mark}")).unwrap();
        }
    }

    /// Start a run on a `public/` that holds one proof: the proof it moved.
    fn moved(l: &Layout) -> Earlier {
        let mut earlier = l.create().unwrap();
        assert_eq!(earlier.len(), 1);
        earlier.pop().unwrap()
    }

    /// Whether `dir` has the name of a directory that keeps a proof of `kind`: the kind, the
    /// time it was moved, and a number where the name was taken.
    fn named_for(dir: &Path, kind: ProofKind) -> bool {
        let name = dir.file_name().unwrap().to_string_lossy().into_owned();
        let digits = |s: &str| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit());
        let Some(time) = name.strip_prefix(&format!("{}-", kind.place())) else {
            return false;
        };
        let (time, number) = time.split_at(time.len().min(16));
        time.len() == 16
            && digits(&time[..8])
            && &time[8..9] == "T"
            && digits(&time[9..15])
            && &time[15..] == "Z"
            && (number.is_empty() || number.strip_prefix('-').is_some_and(digits))
    }

    /// `dir`, under `private/earlier/` and named for `kind`, holds exactly the proof
    /// [`released`] wrote with `mark`.
    fn kept_earlier(dir: &Path, kind: ProofKind, mark: &str) {
        assert!(named_for(dir, kind), "{}", dir.display());
        let mut files = files_of(kind);
        files.sort();
        assert_eq!(names(dir), files);
        for name in files {
            assert_eq!(
                std::fs::read_to_string(dir.join(name)).unwrap(),
                format!("{name} {mark}")
            );
        }
    }

    // A proof that an earlier run released is moved to a directory of its own under
    // `private/earlier/`, whole, by the run that takes `public/` over: every kind, and all
    // three from one output directory.
    #[test]
    fn a_finished_proof_is_moved_to_a_directory_of_its_own_and_not_deleted() {
        let d = tempfile::tempdir().unwrap();
        let l = Layout::new(&d.path().join("out"));
        let mut kept = Vec::new();
        for kind in ProofKind::ALL {
            released(&l, kind, "first");
            l.require_own_public().unwrap();
            assert_eq!(l.proofs_in_public(), [kind]);
            let earlier = moved(&l);
            assert!(l.proofs_in_public().is_empty());
            assert_eq!((earlier.kind, &earlier.files), (kind, &files_of(kind)));
            assert_eq!(earlier.dir.parent(), Some(l.private(EARLIER).as_path()));
            assert_eq!(names(&l.public), Vec::<String>::new());
            l.require_empty_public().unwrap();
            kept_earlier(&earlier.dir, kind, "first");
            // The line names the proof, its files and both places, and the last line of a run
            // that then fails names the place again.
            let line = earlier.moved(&l.public);
            assert!(
                line.starts_with("earlier proof: ")
                    && line.contains(&format!("held a {} proof", kind.name()))
                    && line.contains(&format!("({})", files_of(kind).join(", ")))
                    && line.contains(&format!("`{}`", earlier.dir.display()))
                    && line.contains(&format!("`{}`", l.public.display())),
                "{line}"
            );
            let again = earlier.after_an_error();
            assert!(
                again.contains(kind.name()) && again.contains(&earlier.dir.display().to_string()),
                "{again}"
            );
            kept.push(earlier.dir);
        }
        // Each has a directory of its own: the three are there side by side.
        assert_eq!(names(&l.private(EARLIER)).len(), 3);
        for (kind, dir) in ProofKind::ALL.into_iter().zip(&kept) {
            kept_earlier(dir, kind, "first");
        }
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let mode = |p: &Path| std::fs::metadata(p).unwrap().permissions().mode() & 0o777;
            assert_eq!(mode(&l.private), 0o700);
            assert_eq!(mode(&l.private(EARLIER)), 0o700);
        }
    }

    // No proof under `private/earlier/` is replaced or removed. A second proof of a kind gets a
    // directory of its own beside the first, also in the same second, and a run that finds no
    // proof in `public/` adds none. What somebody put there stays.
    #[test]
    fn every_proof_moved_out_of_public_is_kept() {
        let d = tempfile::tempdir().unwrap();
        let l = Layout::new(&d.path().join("out"));
        released(&l, ProofKind::Compress, "first");
        let compress = moved(&l);
        std::fs::write(compress.dir.join("notes.txt"), b"mine").unwrap();
        let mut wraps = Vec::new();
        for mark in ["first", "second", "third"] {
            released(&l, ProofKind::Groth16, mark);
            wraps.push(moved(&l).dir);
        }
        assert_eq!(names(&l.private(EARLIER)).len(), 4);
        for (mark, dir) in ["first", "second", "third"].into_iter().zip(&wraps) {
            kept_earlier(dir, ProofKind::Groth16, mark);
        }
        // Their names sort in the order in which they were moved.
        let mut sorted = wraps.clone();
        sorted.sort();
        assert_eq!(sorted, wraps);
        std::fs::remove_file(compress.dir.join("notes.txt")).unwrap();
        kept_earlier(&compress.dir, ProofKind::Compress, "first");
        // A run that finds no proof in `public/` adds nothing: not one that finds it empty,
        // and not one that finds a dry run's files.
        assert!(l.create().unwrap().is_empty());
        for name in [COMMITTED, STATEMENT_JSON] {
            std::fs::write(l.public(name), b"a dry run's").unwrap();
        }
        assert!(l.create().unwrap().is_empty());
        assert_eq!(names(&l.private(EARLIER)).len(), 4);
    }

    #[test]
    fn a_time_stands_in_a_name_as_its_date_and_time_of_day() {
        use std::time::{Duration, UNIX_EPOCH};
        let at = |secs| stamp(UNIX_EPOCH + Duration::from_secs(secs));
        assert_eq!(at(0), "19700101T000000Z");
        assert_eq!(at(946_684_799), "19991231T235959Z");
        // A leap day, in a year that a century rule gives one and in one it takes from.
        assert_eq!(at(951_782_400), "20000229T000000Z");
        assert_eq!(at(1_709_208_000), "20240229T120000Z");
        assert_eq!(at(4_107_542_399), "21000228T235959Z");
        assert_eq!(at(4_107_542_400), "21000301T000000Z");
        assert_eq!(at(1_798_280_130), "20261226T101530Z");
        assert_eq!(
            stamp(UNIX_EPOCH - Duration::from_secs(5)),
            "19700101T000000Z"
        );
    }

    // The files of a dry run alone are no proof: they are removed, and nothing is kept of them.
    #[test]
    fn the_files_of_a_dry_run_are_removed() {
        let d = tempfile::tempdir().unwrap();
        let l = Layout::new(&d.path().join("out"));
        l.make().unwrap();
        for name in [COMMITTED, STATEMENT_JSON] {
            std::fs::write(l.public(name), b"a dry run's").unwrap();
        }
        l.require_own_public().unwrap();
        assert!(l.proofs_in_public().is_empty());
        assert!(l.create().unwrap().is_empty());
        assert_eq!(names(&l.public), Vec::<String>::new());
        assert!(!l.private(EARLIER).exists());
    }

    // Only a whole proof is moved: every file of its kind is there, and none is empty. A set
    // with a file missing or an empty file, as a copy that broke off leaves it, is no finished
    // proof: it is removed like a dry run's files, and what is under `private/earlier/` is
    // untouched.
    #[test]
    fn a_set_that_is_not_whole_is_removed_and_the_earlier_proofs_stay() {
        let d = tempfile::tempdir().unwrap();
        let l = Layout::new(&d.path().join("out"));
        released(&l, ProofKind::Compress, "first");
        let first = moved(&l).dir;
        let not_whole = |l: &Layout| {
            l.require_own_public().unwrap();
            assert!(l.proofs_in_public().is_empty());
            assert!(l.create().unwrap().is_empty());
            assert_eq!(names(&l.public), Vec::<String>::new());
            assert_eq!(names(&l.private(EARLIER)).len(), 1);
            kept_earlier(&first, ProofKind::Compress, "first");
        };
        // The proof file alone, and empty.
        std::fs::write(l.public(PROOF), b"").unwrap();
        not_whole(&l);
        // Without one of the files `verify` reads, and with one of them empty, for each kind.
        for kind in ProofKind::ALL {
            for file in kind.files() {
                released(&l, kind, "second");
                std::fs::remove_file(l.public(file)).unwrap();
                not_whole(&l);
                released(&l, kind, "second");
                std::fs::write(l.public(file), b"").unwrap();
                not_whole(&l);
            }
        }
        // The files of two proofs, which no run leaves: each proof is whole, and takes the
        // files of its kind.
        released(&l, ProofKind::Compress, "second");
        std::fs::write(l.public(GROTH16_PROOF), b"a wrap").unwrap();
        l.require_own_public().unwrap();
        assert_eq!(
            l.proofs_in_public(),
            [ProofKind::Compress, ProofKind::Groth16]
        );
        let both = l.create().unwrap();
        let kinds: Vec<ProofKind> = both.iter().map(|earlier| earlier.kind).collect();
        assert_eq!(kinds, [ProofKind::Compress, ProofKind::Groth16]);
        assert_eq!(
            names(&both[0].dir),
            [BUNDLE, COMMITTED, PROOF, STATEMENT_JSON]
        );
        assert_eq!(
            names(&both[1].dir),
            [COMMITTED, GROTH16_PROOF, STATEMENT_JSON]
        );
        assert_eq!(names(&l.public), Vec::<String>::new());
        assert_eq!(names(&l.private(EARLIER)).len(), 3);
        kept_earlier(&first, ProofKind::Compress, "first");
    }

    // `statement.json` is for the reader, and `verify` does not read it: a proof whose
    // `statement.json` was taken away, or emptied, is the finished proof it was. It is moved,
    // with the files it has.
    #[test]
    fn a_proof_without_its_statement_json_is_whole_and_is_moved() {
        let d = tempfile::tempdir().unwrap();
        let l = Layout::new(&d.path().join("out"));
        for kind in ProofKind::ALL {
            released(&l, kind, "first");
            std::fs::remove_file(l.public(STATEMENT_JSON)).unwrap();
            l.require_own_public().unwrap();
            assert_eq!(l.proofs_in_public(), [kind]);
            let earlier = moved(&l);
            assert_eq!(earlier.files, kind.files());
            let mut read = kind.files().to_vec();
            read.sort();
            assert_eq!(names(&earlier.dir), read);
            for name in read {
                assert_eq!(
                    std::fs::read_to_string(earlier.dir.join(name)).unwrap(),
                    format!("{name} first")
                );
            }
            let line = earlier.moved(&l.public);
            assert!(!line.contains(STATEMENT_JSON), "{line}");
            assert_eq!(names(&l.public), Vec::<String>::new());
            // Emptied: it goes along as it is.
            released(&l, kind, "second");
            std::fs::write(l.public(STATEMENT_JSON), b"").unwrap();
            assert_eq!(l.proofs_in_public(), [kind]);
            let earlier = moved(&l);
            assert_eq!(earlier.files, files_of(kind));
            assert_eq!(names(&l.public), Vec::<String>::new());
        }
        assert_eq!(names(&l.private(EARLIER)).len(), 6);
    }

    // What is not this tool's refuses the run before anything is changed: the proof beside it
    // stays in `public/`, and nothing is moved.
    #[test]
    fn a_foreign_file_refuses_the_run_before_anything_is_changed() {
        let d = tempfile::tempdir().unwrap();
        let l = Layout::new(&d.path().join("out"));
        released(&l, ProofKind::Compress, "first");
        std::fs::write(l.public("notes.txt"), b"mine").unwrap();
        let untouched = |l: &Layout| {
            let mut files = files_of(ProofKind::Compress);
            files.push("notes.txt");
            files.sort();
            assert_eq!(names(&l.public), files);
            assert!(!l.private(EARLIER).exists());
        };
        for way_out in ["prove into an empty --out", "move them out of it"] {
            let e = l.require_own_public_or(way_out).unwrap_err().to_string();
            assert!(
                e.contains("files that are not a proof's (\"notes.txt\")")
                    && e.contains(way_out)
                    && e.contains("Nothing was changed"),
                "{e}"
            );
            untouched(&l);
        }
        std::fs::remove_file(l.public("notes.txt")).unwrap();
        l.require_own_public().unwrap();
        #[cfg(unix)]
        {
            // A link under the name of one of this tool's files is not a file this tool wrote:
            // it is named, and neither followed nor removed.
            let elsewhere = d.path().join("elsewhere");
            std::fs::write(&elsewhere, b"another file").unwrap();
            std::fs::remove_file(l.public(STATEMENT_JSON)).unwrap();
            std::os::unix::fs::symlink(&elsewhere, l.public(STATEMENT_JSON)).unwrap();
            let e = l.require_own_public().unwrap_err().to_string();
            assert!(
                e.contains("(\"statement.json\", which is not a regular file)"),
                "{e}"
            );
            assert!(!l.private(EARLIER).exists());
            std::fs::remove_file(l.public(STATEMENT_JSON)).unwrap();
        }
    }

    // A run that moved a proof and then fails publishes nothing and puts nothing back:
    // `public/` stays empty, the proof stays where it was moved, and the next run leaves it
    // there.
    #[test]
    fn a_failed_run_leaves_public_empty_and_the_earlier_proof_in_its_place() {
        let d = tempfile::tempdir().unwrap();
        let out = d.path().join("out");
        let mut l = Layout::new(&out);
        released(&l, ProofKind::Plonk, "first");
        let earlier = [moved(&l)];
        l.require_empty_public().unwrap();
        // The run wrote a file of its own, and ended before it published.
        l.write_public(STATEMENT_JSON, b"this run's").unwrap();
        drop(l);
        let l = Layout::new(&out);
        assert_eq!(names(&l.public), Vec::<String>::new());
        kept_earlier(&earlier[0].dir, ProofKind::Plonk, "first");
        // Its error ends with where the proof is, whatever kind of error it is.
        let e = crate::advice::with_earlier(anyhow::anyhow!("proving failed"), &earlier);
        assert_eq!(e.to_string(), "proving failed");
        let last = crate::advice::lines(&e).pop().unwrap();
        assert_eq!(
            last,
            format!(
                "earlier proof: the PLONK proof that `public/` held when this run started is \
                 in `{}`",
                earlier[0].dir.display()
            )
        );
        let usage = crate::advice::Kind::Usage.of(anyhow::anyhow!("a flag"));
        let e = crate::advice::with_earlier(usage, &earlier);
        assert_eq!(crate::advice::kind_of(&e), crate::advice::Kind::Usage);
        assert_eq!(crate::advice::lines(&e), [last]);
        // A run that moved nothing says nothing of it.
        let e = crate::advice::with_earlier(anyhow::anyhow!("proving failed"), &[]);
        assert!(crate::advice::lines(&e)
            .iter()
            .all(|line| !line.starts_with("earlier proof")));
        // The next run: nothing to move, and the proof is where it was.
        assert!(l.create().unwrap().is_empty());
        kept_earlier(&earlier[0].dir, ProofKind::Plonk, "first");
    }

    // The proof under `private/earlier/` is a copy that was whole before `public/` was
    // touched: a copy that cannot be made refuses the run, and the proof is still in `public/`.
    #[cfg(unix)]
    #[test]
    fn a_proof_that_cannot_be_moved_stays_in_public() {
        let d = tempfile::tempdir().unwrap();
        let l = Layout::new(&d.path().join("out"));
        released(&l, ProofKind::Compress, "first");
        // A file where the directory of the earlier proofs would be made.
        std::fs::write(l.private(EARLIER), b"in the way").unwrap();
        let e = format!("{:#}", l.create().unwrap_err());
        assert!(
            e.contains("cannot move the COMPRESS proof") && e.contains("nothing there was changed"),
            "{e}"
        );
        let mut files = files_of(ProofKind::Compress);
        files.sort();
        assert_eq!(names(&l.public), files);
    }

    // `public` as a link into the output's own `private/`, as somebody might put it there to
    // have a moved proof back: refused where a run checks `public/` and where it would take it
    // over, and the proof the link leads to is left as it is.
    #[cfg(unix)]
    #[test]
    fn a_public_that_leads_into_private_is_refused() {
        let d = tempfile::tempdir().unwrap();
        let l = Layout::new(&d.path().join("out"));
        released(&l, ProofKind::Compress, "first");
        let kept = moved(&l).dir;
        std::fs::remove_dir(&l.public).unwrap();
        let from_out = Path::new("private/earlier").join(kept.file_name().unwrap());
        std::os::unix::fs::symlink(from_out, &l.public).unwrap();
        assert_eq!(l.proofs_in_public(), [ProofKind::Compress]);
        for refused in [l.require_own_public(), l.create().map(|_| ())] {
            let e = refused.unwrap_err().to_string();
            assert!(
                e.contains("leads into") && e.contains("Nothing was changed"),
                "{e}"
            );
            kept_earlier(&kept, ProofKind::Compress, "first");
        }
        // A link to a directory elsewhere is used as that directory.
        let elsewhere = d.path().join("elsewhere");
        std::fs::create_dir(&elsewhere).unwrap();
        std::fs::remove_file(&l.public).unwrap();
        std::os::unix::fs::symlink(&elsewhere, &l.public).unwrap();
        l.require_own_public().unwrap();
        assert!(l.create().unwrap().is_empty());
        kept_earlier(&kept, ProofKind::Compress, "first");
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
        // A later run moves those files to the proof's place and starts from an empty public/;
        // anything else in it stops the run at the start, before and after.
        std::fs::write(l.public("notes.txt"), b"x").unwrap();
        let later = Layout::new(&out);
        let e = later.require_own_public().unwrap_err().to_string();
        assert!(e.contains("notes.txt") && e.contains("empty --out"), "{e}");
        assert_eq!(moved(&later).kind, ProofKind::Plonk);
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
            // The next run would not start on it: a link is not a file of an earlier run.
            assert!(l.require_own_public().is_err());
            std::fs::remove_file(l.public(COMMITTED)).unwrap();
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
