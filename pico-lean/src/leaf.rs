//! One leaf of a split proof on the host: its input, and the native run of its check.
//!
//! A leaf's input is the four byte vectors the leaf guest reads. The native run is the leaf
//! precheck: the statement crate's `check_leaf`, the code the leaf guest runs, over exactly that
//! input. As with the unsplit precheck, nobody trusts its result; it saves a long proof the guest
//! would refuse, and it gives the two lists the aggregator is handed.

use std::{
    collections::HashSet,
    ops::Range,
    path::{Path, PathBuf},
    process::{Command, Stdio},
    time::Duration,
};

use anyhow::{bail, ensure, Context, Result};

use crate::{
    heapsim, precheck,
    stmt::{self, CheckEvent, GuestRequest, LeafChecked, LeafRecord, PublicEnvTree},
};

/// What the leaf guest reads, in the order it reads it, and the leaf's export as NDJSON, which
/// only the host uses (to name the declaration a failed check stopped at).
#[derive(Clone)]
pub struct LeafInput {
    /// Fresh per leaf. Unlike the unsplit guest's it is committed, in the leaf's record, so it
    /// has to be kept until the aggregator has run: next to the leaf's other private files.
    pub salt: [u8; 32],
    pub request: Vec<u8>,
    pub export: Vec<u8>,
    pub witness: Vec<u8>,
    pub export_ndjson: Vec<u8>,
}

impl LeafInput {
    /// The input of the leaf that establishes the private units `units` of `guest_export` (the
    /// unsplit guest export, as NDJSON). With `wanted`, of what its units reach the leaf is
    /// given only the declarations with these name keys; without, all of it. An earlier private
    /// declaration it is given, it assumes.
    pub fn build(
        guest_export: &[u8],
        tree: &PublicEnvTree,
        request: &GuestRequest,
        units: Range<usize>,
        wanted: Option<&HashSet<Vec<u8>>>,
    ) -> Result<Self> {
        let pruned = match wanted {
            Some(wanted) => {
                stmt::pubenv::prune_for_leaf_keeping(guest_export, tree, units, wanted)?
            }
            None => stmt::pubenv::prune_for_leaf(guest_export, tree, units)?,
        };
        let mut salt = [0u8; 32];
        getrandom::getrandom(&mut salt).map_err(|e| anyhow::anyhow!("OS RNG: {e}"))?;
        let [_, request, export, witness]: [Vec<u8>; 4] =
            stmt::leaf_input_elements(&salt, request, &pruned.export, &pruned.witness)?
                .try_into()
                .map_err(|_| anyhow::anyhow!("a leaf's input is four vectors"))?;
        Ok(Self {
            salt,
            request,
            export,
            witness,
            export_ndjson: pruned.export,
        })
    }

    /// The four vectors as the leaf guest reads them with `read_vec`. Where the leaf's proof is
    /// made, these are written to its stdin.
    pub fn elements(&self) -> [&[u8]; 4] {
        [&self.salt, &self.request, &self.export, &self.witness]
    }

    /// The name of the declaration at `index` of the leaf's export. Private.
    pub fn name_at(&self, index: u64) -> Option<String> {
        let ef = stmt::parse_export(&self.export_ndjson).ok()?;
        let a = stmt::canon::Analysis::new(&ef).ok()?;
        a.names.get(index as usize).cloned()
    }
}

/// How the native run of one leaf ended.
pub enum Outcome {
    /// The check passed. `measured` is what the allocator model counted, when it ran.
    Accepted {
        checked: Box<LeafChecked>,
        measured: Option<precheck::Estimate>,
    },
    /// The allocator model ran out of the leaf guest's heap, while the declaration at index
    /// `at` of the leaf's export was being checked (`None`: while loading).
    OutOfHeap { at: Option<u64> },
    /// The leaf's check refused the input: a rule of the guest, or a type error.
    Refused { at: Option<u64>, why: String },
    /// The run ended in another way (a signal, for one a stack overflow).
    Crashed { why: String },
}

/// Runs the native check of a leaf.
pub trait Runner: Sync {
    fn run(&self, units: &Range<usize>, input: &LeafInput) -> Result<Outcome>;
}

/// The check on a thread of this process, without the allocator model: for tests, where many
/// leaves are run and none is measured.
#[cfg(test)]
pub struct InProcess;

#[cfg(test)]
impl Runner for InProcess {
    fn run(&self, _units: &Range<usize>, input: &LeafInput) -> Result<Outcome> {
        use std::sync::atomic::{AtomicU64, Ordering};
        let request = stmt::decode_request(&input.request)?;
        let witness = match stmt::decode_leaf_witness(&input.witness) {
            Ok(w) => w,
            Err(e) => {
                return Ok(Outcome::Refused {
                    at: None,
                    why: e.to_string(),
                })
            }
        };
        let at = AtomicU64::new(u64::MAX);
        let result = std::thread::scope(|scope| {
            std::thread::Builder::new()
                .name(QUIET.into())
                .stack_size(256 << 20)
                .spawn_scoped(scope, || {
                    stmt::check_leaf_observed(
                        &request,
                        &input.export,
                        &witness,
                        &input.salt,
                        &mut |event| match event {
                            CheckEvent::Before(i) => at.store(i as u64, Ordering::Relaxed),
                            CheckEvent::After(_) => at.store(u64::MAX, Ordering::Relaxed),
                            _ => {}
                        },
                    )
                })
                .expect("a thread for the leaf check")
                .join()
        });
        let at = Some(at.into_inner()).filter(|&i| i != u64::MAX);
        Ok(match result {
            Ok(Ok(checked)) => Outcome::Accepted {
                checked: Box::new(checked),
                measured: None,
            },
            Ok(Err(e)) => Outcome::Refused {
                at,
                why: e.to_string(),
            },
            Err(panic) => Outcome::Refused {
                at,
                why: panic
                    .downcast_ref::<String>()
                    .cloned()
                    .or_else(|| panic.downcast_ref::<&str>().map(|s| s.to_string()))
                    .unwrap_or_else(|| "the checker panicked".into()),
            },
        })
    }
}

/// The name of the threads [`InProcess`] checks on, so that a test can keep the checker's
/// expected panics off its output.
#[cfg(test)]
pub const QUIET: &str = "leaf-check";

// The files of one leaf, in its own directory under `private/split/`.
const SALT: &str = "salt.bin";
const REQUEST: &str = "request.bin";
const EXPORT: &str = "export.bin";
const WITNESS: &str = "witness.bin";
/// The leaf's record: the bytes the leaf guest commits.
pub const RECORD: &str = "record.bin";
/// The two lists the record commits to, as an aggregator request of this one leaf.
const LISTS: &str = "lists.bin";
/// The index of the declaration being checked, while the child runs.
const PROGRESS: &str = "progress";
const LOG: &str = "precheck.log";

/// The directory of the leaf that establishes `units`, under `root`. Named by the units, so
/// that cutting elsewhere leaves the files of an unchanged leaf where they are.
pub fn leaf_dir(root: &Path, units: &Range<usize>) -> PathBuf {
    root.join(format!("leaf-{:06}-{:06}", units.start, units.end))
}

/// The four input vectors of the leaf whose directory is `dir`, as its precheck was given them,
/// in the order the leaf guest reads them.
pub fn read_input(dir: &Path) -> Result<[Vec<u8>; 4]> {
    let read = |name: &str| {
        let path = dir.join(name);
        std::fs::read(&path).with_context(|| format!("`{}`", path.display()))
    };
    Ok([read(SALT)?, read(REQUEST)?, read(EXPORT)?, read(WITNESS)?])
}

/// The check in a child process under the allocator model, as the unsplit precheck runs: one
/// child per leaf, each with the leaf guest's heap as its limit.
pub struct Children {
    /// The `pico-lean` to run as the child.
    pub exe: PathBuf,
    /// `private/split/`.
    pub root: PathBuf,
    /// The leaf guest's heap in bytes; 0 for no limit.
    pub heap_limit: u64,
    /// How long one leaf's check may run.
    pub limit: Duration,
    /// Testing: flip a byte of the witness file of the leaf that starts at this position, after
    /// the host has written it, so that only the leaf's check can refuse it.
    pub corrupt: Option<usize>,
}

impl Runner for Children {
    fn run(&self, units: &Range<usize>, input: &LeafInput) -> Result<Outcome> {
        let dir = leaf_dir(&self.root, units);
        std::fs::create_dir_all(&dir)
            .with_context(|| format!("cannot create `{}`", dir.display()))?;
        for (name, bytes) in [SALT, REQUEST, EXPORT, WITNESS]
            .iter()
            .zip(input.elements())
        {
            std::fs::write(dir.join(name), bytes)?;
        }
        if self.corrupt == Some(units.start) {
            let mut witness = input.witness.clone();
            let last = witness.len() - 1;
            witness[last] ^= 1;
            std::fs::write(dir.join(WITNESS), witness)?;
        }
        for stale in [RECORD, LISTS, PROGRESS] {
            match std::fs::remove_file(dir.join(stale)) {
                Err(e) if e.kind() != std::io::ErrorKind::NotFound => return Err(e.into()),
                _ => {}
            }
        }
        let log = dir.join(LOG);
        let mut child = Command::new(&self.exe);
        child
            .arg("__leaf-precheck")
            .arg(&dir)
            .arg(self.heap_limit.to_string())
            .stdin(Stdio::null())
            .stderr(std::fs::File::create(&log)?);
        let Some((status, stdout)) = precheck::output_within(&mut child, self.limit)
            .context("cannot run a leaf precheck")?
        else {
            bail!(
                "a leaf's native check timed out after {} s and was stopped; details in {} \
                 (private). If the proof needs longer, raise --precheck-timeout <SECONDS>",
                self.limit.as_secs(),
                log.display()
            );
        };
        let at = std::fs::read(dir.join(PROGRESS))
            .ok()
            .and_then(|b| Some(u64::from_le_bytes(b.try_into().ok()?)))
            .filter(|&i| i != u64::MAX);
        if status.code() == Some(heapsim::EXIT_OUT_OF_HEAP) {
            return Ok(Outcome::OutOfHeap { at });
        }
        let why = format!("{status}; details in {} (private)", log.display());
        if status.code().is_none() {
            return Ok(Outcome::Crashed { why });
        }
        if !status.success() {
            return Ok(Outcome::Refused { at, why });
        }
        let measured = String::from_utf8_lossy(&stdout)
            .lines()
            .next()
            .and_then(precheck::Estimate::parse)
            .context("a leaf precheck printed no estimate")?;
        let record = std::fs::read(dir.join(RECORD))?;
        let lists = std::fs::read(dir.join(LISTS))?;
        Ok(Outcome::Accepted {
            checked: Box::new(read_checked(&record, &lists)?),
            measured: Some(measured),
        })
    }
}

/// A leaf's result as its child wrote it: the record, and the lists as a one-leaf request.
fn write_checked(request: &GuestRequest, checked: &LeafChecked) -> (Vec<u8>, Vec<u8>) {
    let lists = stmt::AggRequest::from_leaves(0, request, std::slice::from_ref(checked));
    (checked.record.encode().to_vec(), lists.encode())
}

fn read_checked(record: &[u8], lists: &[u8]) -> Result<LeafChecked> {
    let record = LeafRecord::decode(record)?;
    let mut lists = stmt::decode_agg_request(lists)?;
    ensure!(lists.leaves.len() == 1, "a leaf's lists hold one leaf");
    let leaf = lists.leaves.remove(0);
    ensure!(
        leaf.target == record.target && leaf.salt == record.salt,
        "a leaf's lists and its record disagree"
    );
    Ok(LeafChecked {
        record,
        assumed: leaf.assumed,
        established: leaf.established,
    })
}

/// The child: the leaf's check under the allocator model, over the files of `dir`. Writes the
/// record and the lists there, and prints what the model counted.
pub fn check_in_process(dir: &Path, heap_limit: u64) -> Result<()> {
    use std::os::unix::fs::FileExt;
    // Opened before the model starts. A write to it requests no memory.
    let progress = std::fs::File::create(dir.join(PROGRESS))?;
    let note = |index: u64| {
        let _ = progress.write_all_at(&index.to_le_bytes(), 0);
    };
    note(u64::MAX);
    heapsim::start(heap_limit);
    // In the order the leaf guest reads them.
    let salt: [u8; 32] = std::fs::read(dir.join(SALT))?
        .try_into()
        .map_err(|_| anyhow::anyhow!("the salt must be 32 bytes"))?;
    let request = stmt::decode_request(&std::fs::read(dir.join(REQUEST))?)?;
    let export = std::fs::read(dir.join(EXPORT))?;
    let witness = stmt::decode_leaf_witness(&std::fs::read(dir.join(WITNESS))?)?;
    // Bytes requested before type checking starts.
    let mut load_bytes = 0;
    let checked =
        stmt::check_leaf_observed(
            &request,
            &export,
            &witness,
            &salt,
            &mut |event| match event {
                CheckEvent::Ready => load_bytes = heapsim::mark().bytes,
                CheckEvent::Before(i) => note(i as u64),
                CheckEvent::After(_) => note(u64::MAX),
                CheckEvent::Loaded => {}
            },
        )?;
    eprintln!("leaf precheck passed");
    // Stop the model before the output below allocates.
    let stats = heapsim::stop();
    let (record, lists) = write_checked(&request, &checked);
    std::fs::write(dir.join(RECORD), record)?;
    std::fs::write(dir.join(LISTS), lists)?;
    println!(
        "heap_peak={} bytes={} load_bytes={load_bytes}",
        stats.heap_peak, stats.bytes
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::stmt::{ListEntry, TargetReport};

    #[test]
    fn a_leaf_result_reads_back_as_its_child_wrote_it() {
        let request = GuestRequest {
            target: "Priv.t".into(),
            axiom_whitelist: vec![],
            public_env_root: [7; 32],
        };
        let entry = |k: u8| ListEntry {
            key: vec![1, 0, 0, 0, 1, k],
            digest: [k; 32],
        };
        let checked = LeafChecked {
            record: LeafRecord {
                context: [1; 32],
                assumed_commitment: [2; 32],
                established_commitment: [3; 32],
                target: Some(TargetReport {
                    index: 1,
                    statement_digest: [4; 32],
                }),
                salt: [5; 32],
            },
            assumed: vec![entry(b'a')],
            established: vec![entry(b'b'), entry(b'c')],
        };
        let (record, lists) = write_checked(&request, &checked);
        assert_eq!(record.len(), stmt::LEAF_RECORD_LEN);
        assert_eq!(read_checked(&record, &lists).unwrap(), checked);
        // Lists that belong to another record are refused.
        let mut other = checked.clone();
        other.record.salt = [6; 32];
        let (_, other_lists) = write_checked(&request, &other);
        assert!(read_checked(&record, &other_lists).is_err());
        assert!(read_checked(&record[..100], &lists).is_err());
    }

    #[test]
    fn a_leaf_directory_is_named_by_its_units() {
        let d = leaf_dir(Path::new("split"), &(3..17));
        assert_eq!(d, Path::new("split/leaf-000003-000017"));
    }
}
