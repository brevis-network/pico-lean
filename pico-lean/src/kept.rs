//! A finished proof, kept under `private/release/` from the moment it exists until it is in
//! `public/`.
//!
//! Proving takes minutes to hours, and what follows it can fail for reasons that have nothing
//! to do with the proof: the gnark step of a wrap, a full disk, an output directory that cannot
//! be written. So the first thing done with a fresh proof is to put it on disk, with the bundle
//! that names its program and the bytes it committed, before any check and before anything is
//! written for the verifier. The run then releases it from what was kept, and removes what was
//! kept when the release is done.
//!
//! What a run could not release stays. The same command, run again, finds it where it would
//! start proving, and releases it instead, if it is a proof of exactly what is asked then: the
//! same statement and the same program, verified again. Nothing here is trusted for being
//! here: a kept proof is held to what the run that finds it computed for itself.
//!
//! Everything kept is private. A COMPRESS proof shows the scale of the Lean proof as the
//! released one does; the input of a wrap is the proof the wrap hides.

use std::path::{Path, PathBuf};

use anyhow::{bail, ensure, Context, Result};
use pico_prover::{WRAP_CONSTRAINTS_FILE, WRAP_WITNESS_FILE};

use crate::{exclusive::write_whole, layout::Layout, prove::Fresh, wrap};

/// The directory of a kept proof, under `private/`.
pub const DIR: &str = "release";
const PROOF: &str = "proof.bin";
const BUNDLE: &str = "bundle.bin";
const COMMITTED: &str = "committed.bin";
/// The directory, in [`DIR`], of the two files gnark makes a wrap from.
const WRAP_INPUT: &str = "wrap";
/// Written last: a directory without it is a save that was interrupted, and holds no proof.
const STATE: &str = "state.json";
const FORMAT: u64 = 1;

/// `test-faults` builds only: when set, a finished proof that passed its checks is not written
/// into `public/`: the release fails there, as it does when the output directory cannot be
/// written.
#[cfg(feature = "test-faults")]
pub const FAIL_VAR: &str = "PICO_LEAN_RELEASE_FAILS";

/// A finished proof as it is released: what the checks before a release are made on, and what
/// `public/` is written from.
pub struct Finished {
    pub proof: Proof,
    /// The bundle that names the program the proof is of.
    pub vk_bundle: Vec<u8>,
    /// The bytes the guest committed.
    pub committed: Vec<u8>,
    /// Where the proof is kept, if it is: `None` for one that could not be put on disk.
    pub kept: Option<PathBuf>,
    /// The wrap the run that made the proof was asked for, by its flag. Only for messages: a
    /// kept input serves either wrap.
    pub wrap_asked: Option<String>,
}

pub enum Proof {
    /// A COMPRESS envelope.
    Compress(Vec<u8>),
    /// The directory that holds what gnark makes a wrap from: the wrap circuit and its witness,
    /// as Pico writes them.
    WrapInput(PathBuf),
}

impl Proof {
    /// Whether this proof is what a run with this wrap, or with none, releases.
    pub fn serves(&self, wrap: Option<wrap::System>) -> bool {
        matches!(
            (self, wrap),
            (Proof::Compress(_), None) | (Proof::WrapInput(_), Some(_))
        )
    }

    /// What it is, for a message.
    pub fn kind(&self) -> &'static str {
        match self {
            Proof::Compress(_) => "a COMPRESS proof",
            Proof::WrapInput(_) => "the input of a gnark wrap",
        }
    }
}

fn dir(out: &Layout) -> PathBuf {
    out.private(DIR)
}

/// The name, under `private/`, of the directory this process fills before it is moved into
/// place as [`DIR`]. A run that is killed leaves it, and the next run removes it
/// (`Layout::clear_leftovers`).
fn filling_name() -> String {
    format!("{}{}", crate::layout::KEPT_FILLING, std::process::id())
}

/// Remove what is kept in `out`, if anything. A failure to remove is said and is not an error
/// of the run: what stays is looked at again, and held to the same checks, by the next run.
pub fn remove(out: &Layout) {
    let dir = dir(out);
    match std::fs::remove_dir_all(&dir) {
        Err(e) if e.kind() != std::io::ErrorKind::NotFound => eprintln!(
            "WARNING: the kept proof in {} could not be removed ({e}); it is private, like \
             everything beside it",
            dir.display()
        ),
        _ => {}
    }
}

/// Fill `private/release/` of `out`: `proof` writes the proof into the directory it is given,
/// and the bundle, the committed bytes and the state file follow. The directory is filled
/// under another name and moved into place whole, with its state file written last, so that
/// what is found there later is a complete save or nothing. Returns where it is.
fn put(
    out: &Layout,
    vk_bundle: &[u8],
    committed: &[u8],
    wrap_asked: Option<&str>,
    proof: impl FnOnce(&Path) -> Result<()>,
) -> Result<PathBuf> {
    let kept = dir(out);
    let filling = out.private(&filling_name());
    // What a run that was killed here left, and a kept proof that no run looked at since.
    for stale in [&filling, &kept] {
        match std::fs::remove_dir_all(stale) {
            Err(e) if e.kind() != std::io::ErrorKind::NotFound => {
                return Err(e).with_context(|| format!("cannot clear `{}`", stale.display()))
            }
            _ => {}
        }
    }
    let fill = || -> Result<()> {
        crate::leaf::private_dir(&filling)
            .with_context(|| format!("cannot create `{}`", filling.display()))?;
        proof(&filling)?;
        write_whole(&filling.join(BUNDLE), vk_bundle)?;
        write_whole(&filling.join(COMMITTED), committed)?;
        let state = serde_json::json!({ "format": FORMAT, "wrap_asked": wrap_asked });
        write_whole(&filling.join(STATE), &serde_json::to_vec_pretty(&state)?)?;
        std::fs::rename(&filling, &kept)
            .with_context(|| format!("cannot write `{}`", kept.display()))
    };
    match fill() {
        Ok(()) => Ok(kept),
        Err(e) => {
            let _ = std::fs::remove_dir_all(&filling);
            Err(e)
        }
    }
}

/// Put a fresh proof on disk, under `private/release/` of `out`, for another process to release: a
/// proof that cannot be written is an error, whatever it is a proof of.
pub fn keep(out: &Layout, fresh: Fresh, vk_bundle: &[u8], committed: &[u8]) -> Result<()> {
    match fresh {
        Fresh::Compress(envelope) => put(out, vk_bundle, committed, None, |dir| {
            write_whole(&dir.join(PROOF), &envelope)
        })
        .map(drop),
        wrapped => save(out, wrapped, vk_bundle, committed).map(drop),
    }
}

/// Put a fresh proof on disk, under `private/release/` of `out`, and give it back as it is
/// released.
///
/// A COMPRESS proof that cannot be saved is still released from memory, with a warning: the
/// run is then no worse off than a run that kept nothing. The input of a wrap has to be on
/// disk for gnark to read it, so a failure to write it is the run's failure.
pub fn save(out: &Layout, fresh: Fresh, vk_bundle: &[u8], committed: &[u8]) -> Result<Finished> {
    match fresh {
        Fresh::Compress(envelope) => {
            let saved = put(out, vk_bundle, committed, None, |dir| {
                write_whole(&dir.join(PROOF), &envelope)
            });
            let kept = match saved {
                Ok(kept) => Some(kept),
                Err(e) => {
                    eprintln!(
                        "WARNING: the finished proof could not be kept on disk ({e:#}). It is \
                         held in memory only: if what follows fails, it is lost with this run"
                    );
                    None
                }
            };
            Ok(Finished {
                proof: Proof::Compress(envelope),
                vk_bundle: vk_bundle.to_vec(),
                committed: committed.to_vec(),
                kept,
                wrap_asked: None,
            })
        }
        Fresh::Wrapped(bundle, system) => {
            let asked = system.flag();
            // The bundle is dropped with the closure, before gnark runs.
            let kept = put(out, vk_bundle, committed, Some(asked), move |dir| {
                bundle
                    .write_to(dir.join(WRAP_INPUT))
                    .context("the input of the wrap could not be written")
            })?;
            Ok(Finished {
                proof: Proof::WrapInput(kept.join(WRAP_INPUT)),
                vk_bundle: vk_bundle.to_vec(),
                committed: committed.to_vec(),
                kept: Some(kept),
                wrap_asked: Some(asked.to_string()),
            })
        }
    }
}

/// For a test of another module: keep the input of a wrap as a run that asked for the wrap
/// `asked` keeps it, with these two files for the circuit and the witness.
#[cfg(test)]
pub(crate) fn keep_wrap_input(
    out: &Layout,
    vk_bundle: &[u8],
    committed: &[u8],
    asked: wrap::System,
    files: [&[u8]; 2],
) -> PathBuf {
    put(out, vk_bundle, committed, Some(asked.flag()), |dir| {
        std::fs::create_dir(dir.join(WRAP_INPUT))?;
        let names = [WRAP_CONSTRAINTS_FILE, WRAP_WITNESS_FILE];
        for (name, bytes) in names.iter().zip(files) {
            std::fs::write(dir.join(WRAP_INPUT).join(name), bytes)?;
        }
        Ok(())
    })
    .unwrap()
}

/// The proof kept in `out`, as it was saved. `Ok(None)`: nothing is kept there. An error: what
/// is there is not a complete save of this format; the message says what is wrong with it.
///
/// Nothing is checked here beyond the files being there: a kept proof is held to the statement
/// and the program by the run that releases it.
pub fn load(out: &Layout) -> Result<Option<Finished>> {
    let kept = dir(out);
    if std::fs::symlink_metadata(&kept).is_err() {
        return Ok(None);
    }
    let read = |name: &str| {
        let path = kept.join(name);
        std::fs::read(&path).with_context(|| format!("`{}`", path.display()))
    };
    let state: serde_json::Value =
        serde_json::from_slice(&read(STATE)?).with_context(|| format!("`{STATE}`"))?;
    ensure!(
        state["format"].as_u64() == Some(FORMAT),
        "it was kept by another version of pico-lean"
    );
    let wrap_asked = state["wrap_asked"].as_str().map(str::to_string);
    let input = kept.join(WRAP_INPUT);
    let proof = match (kept.join(PROOF).is_file(), input.is_dir()) {
        (true, false) => Proof::Compress(read(PROOF)?),
        (false, true) => {
            for name in [WRAP_CONSTRAINTS_FILE, WRAP_WITNESS_FILE] {
                ensure!(
                    input.join(name).is_file(),
                    "`{}` is missing",
                    input.join(name).display()
                );
            }
            Proof::WrapInput(input)
        }
        _ => bail!("it holds neither a COMPRESS proof nor the input of a wrap, or both"),
    };
    Ok(Some(Finished {
        proof,
        vk_bundle: read(BUNDLE)?,
        committed: read(COMMITTED)?,
        kept: Some(kept),
        wrap_asked,
    }))
}

/// Copy the two files gnark makes a wrap from, from the kept input `from` into the staging
/// directory `work` of one gnark run. A copy, so that nothing gnark does in its work directory
/// reaches what is kept.
pub fn stage_wrap_input(from: &Path, work: &Path) -> Result<()> {
    for name in [WRAP_CONSTRAINTS_FILE, WRAP_WITNESS_FILE] {
        std::fs::copy(from.join(name), work.join(name))
            .with_context(|| format!("`{}`", from.join(name).display()))?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn layout(dir: &Path) -> Layout {
        let out = Layout::new(dir);
        out.create().unwrap();
        out
    }

    #[test]
    fn a_compress_proof_is_kept_whole_and_read_back_as_saved() {
        let tmp = tempfile::tempdir().unwrap();
        let out = layout(tmp.path());
        assert!(load(&out).unwrap().is_none());
        let fresh = Fresh::Compress(b"the envelope".to_vec());
        let finished = save(&out, fresh, b"the bundle", b"the committed bytes").unwrap();
        let kept = out.private(DIR);
        assert_eq!(finished.kept.as_deref(), Some(kept.as_path()));
        // In `private/`, in a directory that is its owner's alone, and nothing beside it.
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let mode = std::fs::metadata(&kept).unwrap().permissions().mode();
            assert_eq!(mode & 0o777, 0o700);
        }
        let mut names: Vec<_> = std::fs::read_dir(&kept)
            .unwrap()
            .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
            .collect();
        names.sort();
        assert_eq!(names, [BUNDLE, COMMITTED, PROOF, STATE]);
        assert!(!out.private(&filling_name()).exists());
        let back = load(&out).unwrap().unwrap();
        assert!(matches!(&back.proof, Proof::Compress(p) if p == b"the envelope"));
        assert_eq!(back.vk_bundle, b"the bundle");
        assert_eq!(back.committed, b"the committed bytes");
        assert_eq!(back.wrap_asked, None);
        assert!(back.proof.serves(None));
        assert!(!back.proof.serves(Some(wrap::System::Groth16)));
        // It survives the start of the next run on the directory.
        out.create().unwrap();
        assert!(load(&out).unwrap().is_some());
        // A later proof takes its place.
        save(&out, Fresh::Compress(b"another".to_vec()), b"b", b"c").unwrap();
        let back = load(&out).unwrap().unwrap();
        assert!(matches!(&back.proof, Proof::Compress(p) if p == b"another"));
        remove(&out);
        assert!(load(&out).unwrap().is_none() && !kept.exists());
        // Kept for another process to release, it is the same save.
        keep(&out, Fresh::Compress(b"kept".to_vec()), b"b", b"c").unwrap();
        let back = load(&out).unwrap().unwrap();
        assert!(matches!(&back.proof, Proof::Compress(p) if p == b"kept"));
        remove(&out);
        // Nothing to remove is no error.
        remove(&out);
    }

    #[test]
    fn what_is_not_a_complete_save_is_not_a_kept_proof() {
        let tmp = tempfile::tempdir().unwrap();
        let out = layout(tmp.path());
        let kept = out.private(DIR);
        let saved = || {
            remove(&out);
            save(&out, Fresh::Compress(b"p".to_vec()), b"b", b"c").unwrap();
        };
        let refused = || format!("{:#}", load(&out).err().expect("refused"));
        // A save that was interrupted: no state file.
        saved();
        std::fs::remove_file(kept.join(STATE)).unwrap();
        assert!(refused().contains(STATE), "{}", refused());
        // Another format.
        saved();
        std::fs::write(kept.join(STATE), br#"{"format": 2}"#).unwrap();
        assert!(refused().contains("another version"), "{}", refused());
        // A file gone.
        for gone in [PROOF, BUNDLE, COMMITTED] {
            saved();
            std::fs::remove_file(kept.join(gone)).unwrap();
            assert!(load(&out).is_err(), "{gone}");
        }
        // The input of a wrap needs both of its files.
        saved();
        std::fs::remove_file(kept.join(PROOF)).unwrap();
        std::fs::create_dir(kept.join(WRAP_INPUT)).unwrap();
        std::fs::write(kept.join(WRAP_INPUT).join(WRAP_WITNESS_FILE), b"w").unwrap();
        assert!(refused().contains("is missing"), "{}", refused());
        std::fs::write(kept.join(WRAP_INPUT).join(WRAP_CONSTRAINTS_FILE), b"c").unwrap();
        let back = load(&out).unwrap().unwrap();
        assert!(matches!(&back.proof, Proof::WrapInput(dir) if *dir == kept.join(WRAP_INPUT)));
        assert!(back.proof.serves(Some(wrap::System::Groth16)));
        assert!(back.proof.serves(Some(wrap::System::Plonk)));
        assert!(!back.proof.serves(None));
        // Staged for gnark as a copy: the kept files stay where they are.
        let work = tmp.path().join("work");
        std::fs::create_dir(&work).unwrap();
        stage_wrap_input(&kept.join(WRAP_INPUT), &work).unwrap();
        assert_eq!(std::fs::read(work.join(WRAP_WITNESS_FILE)).unwrap(), b"w");
        std::fs::write(work.join(WRAP_WITNESS_FILE), b"changed by gnark").unwrap();
        let kept_witness = kept.join(WRAP_INPUT).join(WRAP_WITNESS_FILE);
        assert_eq!(std::fs::read(kept_witness).unwrap(), b"w");
    }

    #[test]
    fn a_proof_that_cannot_be_kept_is_released_from_memory() {
        let tmp = tempfile::tempdir().unwrap();
        // No `private/` to keep it in: a file stands in its place.
        let out = Layout::new(tmp.path());
        std::fs::write(&out.private, b"").unwrap();
        let fresh = Fresh::Compress(b"the envelope".to_vec());
        let finished = save(&out, fresh, b"b", b"c").unwrap();
        assert!(finished.kept.is_none());
        // Kept for another process, it is an error.
        let fresh = Fresh::Compress(b"the envelope".to_vec());
        assert!(keep(&out, fresh, b"b", b"c").is_err());
        assert!(matches!(&finished.proof, Proof::Compress(p) if p == b"the envelope"));
    }
}
