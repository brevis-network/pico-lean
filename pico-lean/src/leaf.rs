//! One leaf of a split proof on the host: its input, the native run of its check, and the run
//! of its guest in the emulator.
//!
//! A leaf's input is the four byte vectors the leaf guest reads. The native run is the leaf
//! precheck: the statement crate's `check_leaf`, the code the leaf guest runs, over exactly that
//! input. As with the unsplit precheck, nobody trusts its result; it saves a long proof the guest
//! would refuse, and it gives the two lists the aggregator is handed.
//!
//! The emulated run is the leaf guest itself on the same input, without a proof. It gives what
//! no estimate does: the run's exact global row count, which Pico bounds for one proof, and
//! the guest's own verdict on the bytes it will be proved on.

use std::{
    collections::HashSet,
    num::NonZeroUsize,
    ops::Range,
    path::{Path, PathBuf},
    process::{Command, Stdio},
    sync::{Condvar, Mutex},
    time::Duration,
};

use anyhow::{bail, ensure, Context, Result};
use pico_vm::emulator::riscv::record::{get_prover_hardware_config, GpuMemoryTier};

#[cfg(test)]
use crate::stmt::PublicEnvTree;
use crate::{
    heapsim, precheck,
    stmt::{self, CheckEvent, GuestRequest, LeafChecked, LeafRecord},
};

/// What the leaf guest reads, in the order it reads it, and the leaf's declaration names (or
/// NDJSON fallback), which only the host uses (to name the declaration a failed check stopped at).
#[derive(Clone)]
pub struct LeafInput {
    /// Fresh per leaf. Unlike the unsplit guest's it is committed, in the leaf's record, so it
    /// has to be kept until the aggregator has run: next to the leaf's other private files.
    pub salt: [u8; 32],
    pub request: Vec<u8>,
    pub export: Vec<u8>,
    pub witness: Vec<u8>,
    pub export_ndjson: Vec<u8>,
    decl_names: Option<Vec<String>>,
}

impl LeafInput {
    /// The input of the leaf that establishes the private units `units` of `guest_export` (the
    /// unsplit guest export, as NDJSON). With `wanted`, of what its units reach the leaf is
    /// given only the declarations with these name keys; without, all of it. An earlier private
    /// declaration it is given, it assumes.
    #[cfg(test)]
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
        Self::from_pruned(request, pruned)
    }

    /// [`Self::build`] from a pre-indexed [`stmt::pubenv::LeafSlicer`], encoding the leaf binary
    /// export directly without re-parsing `guest_export` or round-tripping through NDJSON.
    pub fn build_from_slicer(
        slicer: &stmt::pubenv::LeafSlicer<'_>,
        request: &GuestRequest,
        units: Range<usize>,
        wanted: Option<&HashSet<Vec<u8>>>,
    ) -> Result<Self> {
        let sliced = slicer.slice_leaf_binary(units, wanted)?;
        let mut salt = [0u8; 32];
        getrandom::getrandom(&mut salt).map_err(|e| anyhow::anyhow!("OS RNG: {e}"))?;
        Ok(Self {
            salt,
            request: stmt::pubenv::encode_request(request),
            export: sliced.export_bin,
            witness: stmt::encode_leaf_witness(&sliced.witness),
            export_ndjson: Vec::new(),
            decl_names: Some(sliced.decl_names),
        })
    }

    #[cfg(test)]
    fn from_pruned(request: &GuestRequest, pruned: stmt::pubenv::LeafPruned) -> Result<Self> {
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
            decl_names: None,
        })
    }

    /// The four vectors as the leaf guest reads them with `read_vec`. They are written to the
    /// leaf's directory when it is checked, and its emulation and its proof read them there.
    pub fn elements(&self) -> [&[u8]; 4] {
        [&self.salt, &self.request, &self.export, &self.witness]
    }

    /// The name of the declaration at `index` of the leaf's export. Private.
    pub fn name_at(&self, index: u64) -> Option<String> {
        if let Some(names) = &self.decl_names {
            return names.get(index as usize).cloned();
        }
        declaration_name(&self.export_ndjson, index)
    }
}

/// The name of the declaration at `index` of an export given as NDJSON. Private.
///
/// Formats the name directly from the parsed export without hashing every expression in the
/// export via `Analysis::new`.
pub fn declaration_name(export_ndjson: &[u8], index: u64) -> Option<String> {
    stmt::pubenv::declaration_name_at(export_ndjson, usize::try_from(index).ok()?)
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

/// Create `dir` for private files, for its owner alone. `private/` above it is so already, but
/// the directory of a split is also copied by itself, to the machine that proves its leaves:
/// it holds the leaves' exports and their salts.
pub fn private_dir(dir: &Path) -> std::io::Result<()> {
    std::fs::create_dir_all(dir)?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        std::fs::set_permissions(dir, std::fs::Permissions::from_mode(0o700))?;
    }
    Ok(())
}

/// The directory of the leaf that establishes `units`, under `root`. Named by the units, so
/// that cutting elsewhere leaves the files of an unchanged leaf where they are.
pub fn leaf_dir(root: &Path, units: &Range<usize>) -> PathBuf {
    root.join(format!("leaf-{:06}-{:06}", units.start, units.end))
}

/// `text` for the terminal: in the name of every leaf's directory ([`leaf_dir`]) a `*` stands
/// for the units. They are positions in the list of the private declarations, so the names of a
/// split's directories say how many declarations there are and where the cuts are. A message
/// about a leaf gives its number in the plan; the directories are in the order of the leaves.
pub fn without_units(text: &str) -> String {
    const NAME: &str = "leaf-";
    let digits = |s: &str| s.bytes().take_while(u8::is_ascii_digit).count();
    let mut said = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(at) = rest.find(NAME) {
        let (before, after) = rest.split_at(at + NAME.len());
        said.push_str(before);
        let first = digits(after);
        let end = after[first..].strip_prefix('-').map_or(0, digits);
        rest = if first > 0 && end > 0 {
            said.push('*');
            &after[first + 1 + end..]
        } else {
            after
        };
    }
    said.push_str(rest);
    said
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

impl Children {
    /// The child that checks the leaf in `dir`, told the heap it may take.
    fn child(&self, dir: &Path) -> Command {
        let mut child = precheck::child_of_this_process(&self.exe);
        child
            .arg("__leaf-precheck")
            .arg(dir)
            .arg(self.heap_limit.to_string())
            .stdin(Stdio::null());
        child
    }
}

impl Runner for Children {
    fn run(&self, units: &Range<usize>, input: &LeafInput) -> Result<Outcome> {
        let dir = leaf_dir(&self.root, units);
        private_dir(&dir).with_context(|| format!("cannot create `{}`", dir.display()))?;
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
        for stale in [RECORD, LISTS, PROGRESS, COUNT] {
            match std::fs::remove_file(dir.join(stale)) {
                Err(e) if e.kind() != std::io::ErrorKind::NotFound => return Err(e.into()),
                _ => {}
            }
        }
        let log = dir.join(LOG);
        let mut child = self.child(&dir);
        child.stderr(std::fs::File::create(&log)?);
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
        let at = precheck::Progress::read(&dir.join(PROGRESS));
        if status.code() == Some(heapsim::EXIT_OUT_OF_HEAP) {
            return Ok(Outcome::OutOfHeap { at });
        }
        precheck::not_a_verdict(status, "a leaf's native check")?;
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

/// What a run of a leaf's guest in the emulator came to. Nothing of it is proved.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Counted {
    pub cycles: u64,
    pub chunks: u32,
    /// The run's global row count, in Pico's unit of 1024 rows: exact for a proof made at the
    /// chunk size the run was emulated with, on cards of the memory tier below.
    pub rows: u64,
    /// The memory tier of the cards the run was emulated for. Pico cuts the records of some
    /// precompiles smaller for cards under 30 GB, and a record's share of the global rows
    /// follows its size: the same run can count a few hundred units more or fewer.
    pub tier: GpuMemoryTier,
}

/// A memory tier as the count's line, `plan.json` and `PICO_GPU_MEM` name it: in GB.
pub fn tier_gb(tier: GpuMemoryTier) -> u64 {
    match tier {
        GpuMemoryTier::Tier24GB => 24,
        GpuMemoryTier::Tier32GB => 32,
    }
}

pub fn tier_of_gb(gb: u64) -> Option<GpuMemoryTier> {
    match gb {
        24 => Some(GpuMemoryTier::Tier24GB),
        32 => Some(GpuMemoryTier::Tier32GB),
        _ => None,
    }
}

/// A leaf's count was taken for cards of another memory tier than those that will prove it.
/// The count is not wrong, but it is not this prover's: the leaf has to be counted again at
/// the prover's tier.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TierMismatch {
    pub counted: GpuMemoryTier,
    pub proving: GpuMemoryTier,
}

impl std::fmt::Display for TierMismatch {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "the leaf's global rows were counted for cards of the {} GB tier, and this machine \
             proves at the {} GB tier: the count depends on it",
            tier_gb(self.counted),
            tier_gb(self.proving)
        )
    }
}

impl std::error::Error for TierMismatch {}

impl Counted {
    /// From a line of `key=value` fields. `cycles`, `chunks` and `rows` are required. A line
    /// without `gpu_mem` is a count for the 32 GB tier: what every count was before the field.
    pub(crate) fn parse(line: &str) -> Option<Self> {
        let field = |key: &str| field(line, key);
        let number = |key: &str| field(key)?.parse::<u64>().ok();
        Some(Counted {
            cycles: number("cycles")?,
            chunks: u32::try_from(number("chunks")?).ok()?,
            rows: number("rows")?,
            tier: match field("gpu_mem") {
                None => GpuMemoryTier::Tier32GB,
                Some(gb) => tier_of_gb(gb.parse().ok()?)?,
            },
        })
    }
}

/// The value of the field `key` in a count's line of `key=value` fields.
pub(crate) fn field<'a>(line: &'a str, key: &str) -> Option<&'a str> {
    let mut fields = line.split_whitespace().filter_map(|kv| kv.split_once('='));
    fields.find(|(k, _)| *k == key).map(|(_, v)| v)
}

/// The count of a leaf as it is kept in the leaf's directory, beside the input it was taken
/// on: one line, `cycles=<n> chunks=<n> rows=<n> gpu_mem=<24|32> chunk_log2=<n> input=<hex>
/// leaf=<hex>`. `input` is the SHA-256 of the leaf's four input vectors, each behind its
/// length, so that a count is never read for another input than the one it was taken on.
/// `gpu_mem` is the memory tier the run was emulated for. `leaf` is the SHA-256 of the leaf
/// guest's ELF that was run: a count is of one program.
pub const COUNT: &str = "emulated.txt";

/// The SHA-256 of the leaf guest's ELF this `pico-lean` holds, in hex; `None` in a build
/// without the guests.
fn leaf_program() -> Option<String> {
    use sha2::{Digest, Sha256};
    let elf = crate::vkey::Program::Leaf.embedded_elf().ok()?;
    Some(hex::encode(Sha256::digest(elf)))
}

/// What a count names its input by: the SHA-256 of the input vectors, each behind its length.
pub(crate) fn input_digest(input: &[Vec<u8>]) -> String {
    use sha2::{Digest, Sha256};
    let mut hasher = Sha256::new();
    for element in input {
        hasher.update((element.len() as u64).to_le_bytes());
        hasher.update(element);
    }
    hex::encode(hasher.finalize())
}

/// Whether the leaf in `dir` may be proved at chunks of `2^chunk_log2` instructions on cards
/// of the memory tier `tier`, by the count its run in the emulator left there: `Ok` with the
/// count when it is within `row_limit`. An error says what is wrong: no count (the leaf was
/// never run in the emulator), a count taken on another input, by another leaf program, at
/// another chunk size or for another tier (that one is a [`TierMismatch`]), or a count over
/// the limit. A count without a program is taken as this one's. For the step that
/// proves a leaf, before it spends a proof on a run Pico would refuse at its root; the caller
/// decides whether a missing count stops it.
pub fn count_before_proving(
    dir: &Path,
    chunk_log2: u8,
    row_limit: u64,
    tier: GpuMemoryTier,
) -> Result<Counted> {
    let path = dir.join(COUNT);
    let line = std::fs::read_to_string(&path).with_context(|| {
        format!(
            "the leaf has no count of its global rows (`{}`): run it in the emulator first",
            path.display()
        )
    })?;
    let input = read_input(dir)?;
    verify_count_line(&line, &input, chunk_log2, row_limit, tier)
}

/// Like [`count_before_proving`], reusing a leaf `input` that the caller has already loaded into
/// memory so `export.bin` and `witness.bin` are not read from disk a second time.
pub fn count_before_proving_with_input(
    dir: &Path,
    input: &[Vec<u8>],
    chunk_log2: u8,
    row_limit: u64,
    tier: GpuMemoryTier,
) -> Result<Counted> {
    let path = dir.join(COUNT);
    let line = std::fs::read_to_string(&path).with_context(|| {
        format!(
            "the leaf has no count of its global rows (`{}`): run it in the emulator first",
            path.display()
        )
    })?;
    verify_count_line(&line, input, chunk_log2, row_limit, tier)
}

fn verify_count_line(
    line: &str,
    input: &[Vec<u8>],
    chunk_log2: u8,
    row_limit: u64,
    tier: GpuMemoryTier,
) -> Result<Counted> {
    let counted = Counted::parse(line).context("the leaf's count is not readable")?;
    let field = |key: &str| {
        line.split_whitespace()
            .filter_map(|kv| kv.split_once('='))
            .find(|(k, _)| *k == key)
            .map(|(_, v)| v.to_string())
    };
    ensure!(
        field("input") == Some(input_digest(input)),
        "the leaf's count was taken on another input than the one in its directory"
    );
    if let (Some(counted), Some(held)) = (field("leaf"), leaf_program()) {
        ensure!(
            counted == held,
            "the leaf's global rows were counted with another leaf program than the one this \
             pico-lean holds: run it in the emulator again"
        );
    }
    ensure!(
        field("chunk_log2") == Some(chunk_log2.to_string()),
        "the leaf's global rows were counted at another chunk size than 2^{chunk_log2}, and \
         the count depends on it: run it in the emulator at this chunk size"
    );
    if counted.tier != tier {
        return Err(anyhow::Error::new(TierMismatch {
            counted: counted.tier,
            proving: tier,
        }));
    }
    ensure!(
        counted.rows <= row_limit,
        "the leaf's run takes {} units of global rows ({} of the limit of one proof): it \
         cannot be proved, and has to be cut again",
        counted.rows,
        crate::rows::percent(counted.rows, row_limit)
    );
    Ok(counted)
}

/// Runs a leaf's guest in the emulator on its input, for the run's exact global row count.
pub trait Counter: Sync {
    /// `record` is what the native check of the leaf's stored input returned. The guest must
    /// commit exactly these bytes: an error says that it did not, or that it refused the input.
    fn count(&self, units: &Range<usize>, record: &[u8]) -> Result<Counted>;

    /// Like [`Self::count`], optionally stopping emulation early once accumulated global rows
    /// exceed `stop_over` (used for multi-unit leaves that will be re-cut as soon as overflow is
    /// observed).
    fn count_with_limit(
        &self,
        units: &Range<usize>,
        record: &[u8],
        _stop_over: Option<u64>,
    ) -> Result<Counted> {
        self.count(units, record)
    }
}

const EMULATE_LOG: &str = "emulate.log";

/// The embedded leaf guest in Pico's emulator, one child process per leaf, over the files the
/// leaf's precheck was given. Each run has the bounded record queue of `rows::execute`.
pub struct Emulated {
    /// The `pico-lean` to run as the child.
    pub exe: PathBuf,
    /// `private/split/`.
    pub root: PathBuf,
    /// log2 of the instructions per chunk the leaves will be proved with: the count is that of
    /// a proof at this chunk size.
    pub chunk_log2: u8,
    /// Replay workers of the snapshot pipeline (`None`: match `counters`).
    pub workers: Option<NonZeroUsize>,
    /// Threads that shape a run's records while its emulator goes on.
    pub counters: NonZeroUsize,
    /// The memory tier of the cards that will prove the leaves: the child is told to emulate
    /// for it (`PICO_GPU_MEM`), whatever this process's own tier is.
    pub tier: GpuMemoryTier,
    /// How many leaves are in the emulator at once.
    slots: Mutex<usize>,
    freed: Condvar,
}

impl Emulated {
    pub fn new(
        exe: PathBuf,
        root: PathBuf,
        chunk_log2: u8,
        counters: NonZeroUsize,
        at_once: NonZeroUsize,
        tier: GpuMemoryTier,
    ) -> Self {
        Emulated {
            exe,
            root,
            chunk_log2,
            workers: None,
            counters,
            tier,
            slots: Mutex::new(at_once.get()),
            freed: Condvar::new(),
        }
    }

    /// Set the replay-worker count passed to each `__leaf-emulate` child process.
    pub fn with_workers(mut self, workers: NonZeroUsize) -> Self {
        self.workers = Some(workers);
        self
    }

    /// The child that emulates the leaf in `dir`: told the chunk size, its counters (and optional
    /// replay workers and `stop_over` ceiling) and, by `PICO_GPU_MEM`, the memory tier to emulate
    /// for.
    fn child(&self, dir: &Path, stop_over: Option<u64>) -> Command {
        let mut child = precheck::child_of_this_process(&self.exe);
        child
            .arg("__leaf-emulate")
            .arg(dir)
            .arg(self.chunk_log2.to_string())
            .arg(self.counters.to_string());
        if let Some(workers) = self.workers {
            child.arg("--workers").arg(workers.to_string());
        }
        if let Some(limit) = stop_over {
            child.arg("--stop-over").arg(limit.to_string());
        }
        child
            .env("PICO_GPU_MEM", format!("{}gb", tier_gb(self.tier)))
            .stdin(Stdio::null());
        child
    }
}

impl Counter for Emulated {
    fn count(&self, units: &Range<usize>, _record: &[u8]) -> Result<Counted> {
        self.count_stored(units)
    }

    fn count_with_limit(
        &self,
        units: &Range<usize>,
        _record: &[u8],
        stop_over: Option<u64>,
    ) -> Result<Counted> {
        self.count_stored_with_limit(units, stop_over)
    }
}

impl Emulated {
    /// Run the leaf whose files are stored under [`Self::root`] in the emulator, and keep its
    /// count in its directory. The guest must commit the record stored there.
    pub fn count_stored(&self, units: &Range<usize>) -> Result<Counted> {
        self.count_stored_with_limit(units, None)
    }

    /// Like [`Self::count_stored`], aborting emulation early when `stop_over` is `Some(limit)` and
    /// accumulated global rows exceed `limit` (without writing an incomplete `emulated.txt`).
    pub fn count_stored_with_limit(
        &self,
        units: &Range<usize>,
        stop_over: Option<u64>,
    ) -> Result<Counted> {
        // Wait for one of the slots; give it back when this run is over, however it ends.
        struct Slot<'a>(&'a Emulated);
        impl Drop for Slot<'_> {
            fn drop(&mut self) {
                *self.0.slots.lock().unwrap() += 1;
                self.0.freed.notify_one();
            }
        }
        let mut free = self.slots.lock().unwrap();
        while *free == 0 {
            free = self.freed.wait(free).unwrap();
        }
        *free -= 1;
        drop(free);
        let _slot = Slot(self);

        // The child reads the input and the record from the leaf's directory, where the
        // precheck left them.
        let dir = leaf_dir(&self.root, units);
        let log = dir.join(EMULATE_LOG);
        let mut child = self.child(&dir, stop_over);
        child.stderr(std::fs::File::create(&log)?);
        let output = child
            .output()
            .context("cannot run a leaf in the emulator")?;
        precheck::not_a_verdict(output.status, "a leaf guest's run in the emulator")?;
        ensure!(
            output.status.success(),
            "the leaf guest's run in the emulator failed ({}); details in {} (private)",
            output.status,
            log.display()
        );
        let stdout = String::from_utf8_lossy(&output.stdout);
        let line = stdout.lines().next().unwrap_or("");
        let counted = Counted::parse(line).context("a leaf's emulation printed no count")?;
        ensure!(
            counted.tier == self.tier,
            "a leaf was emulated for cards of the {} GB tier, not the {} GB tier asked for",
            tier_gb(counted.tier),
            tier_gb(self.tier)
        );
        if field(line, "stopped_over") == Some("true") {
            return Ok(counted);
        }
        // Kept with the leaf, for the step that proves it, on this machine or another.
        // The child is this program: the leaf guest it ran is the one held here.
        let leaf = leaf_program().map_or(String::new(), |elf| format!(" leaf={elf}"));
        std::fs::write(
            dir.join(COUNT),
            format!(
                "{line} chunk_log2={} input={}{leaf}\n",
                self.chunk_log2,
                input_digest(&read_input(&dir)?)
            ),
        )?;
        Ok(counted)
    }
}

/// The child: the embedded leaf guest in the emulator over the files of `dir`. When `stop_over`
/// is `Some(limit)`, emulation aborts early as soon as global rows exceed `limit`; otherwise the
/// guest runs to completion and must commit the record the native check wrote there.
pub fn emulate_in_process(
    dir: &Path,
    chunk_log2: u8,
    counters: NonZeroUsize,
    workers: Option<NonZeroUsize>,
    stop_over: Option<u64>,
) -> Result<()> {
    precheck::end_with_parent();
    let elf = crate::vkey::Program::Leaf.embedded_elf()?;
    let input = read_input(dir)?;
    let record = std::fs::read(dir.join(RECORD))?;
    let run = match workers {
        Some(w) => {
            crate::rows::execute_with_workers(elf, &input, 1 << chunk_log2, w, counters, stop_over)
        }
        None => crate::rows::execute(elf, &input, 1 << chunk_log2, counters, stop_over),
    }
    .map_err(|e| anyhow::anyhow!("the leaf guest did not accept its input: {e}"))?;
    if run.complete {
        ensure!(
            run.committed_bytes == record,
            "the leaf guest committed other bytes than the record of the native check"
        );
    }
    let rows = run.rows.map_err(|why| {
        anyhow::anyhow!("a record of the run has no shape the prover takes: {why}")
    })?;
    // The tier the run was emulated for: latched by its first record from `PICO_GPU_MEM`, or
    // the 32 GB tier without it.
    let tier = get_prover_hardware_config().tier();
    let stopped_suffix = if run.complete {
        ""
    } else {
        " stopped_over=true"
    };
    println!(
        "cycles={} chunks={} rows={rows} gpu_mem={}{stopped_suffix}",
        run.cycles,
        run.chunks,
        tier_gb(tier)
    );
    Ok(())
}

/// The result of the native check of the leaf whose directory is `dir`, as its child left it:
/// the record the leaf guest must commit, and the two lists the aggregator is given.
pub fn read_result(dir: &Path) -> Result<LeafChecked> {
    let read = |name: &str| {
        let path = dir.join(name);
        std::fs::read(&path).with_context(|| format!("`{}`", path.display()))
    };
    read_checked(&read(RECORD)?, &read(LISTS)?)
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
    precheck::end_with_parent();
    let progress = precheck::Progress::create(&dir.join(PROGRESS))?;
    heapsim::start(heap_limit);
    // In the order the leaf guest reads them: drop the raw export buffer before reading the
    // witness so the precheck heap model tracks the guest's staged peak.
    let salt: [u8; 32] = std::fs::read(dir.join(SALT))?
        .try_into()
        .map_err(|_| anyhow::anyhow!("the salt must be 32 bytes"))?;
    let request = {
        let raw = std::fs::read(dir.join(REQUEST))?;
        stmt::decode_request(&raw)?
    };
    let export = std::fs::read(dir.join(EXPORT))?;
    let witness = {
        let raw = std::fs::read(dir.join(WITNESS))?;
        stmt::decode_leaf_witness(&raw)?
    };
    // The counters when type checking starts: what loading the leaf's export took.
    let mut step_recorder = stmt::pubenv::lookup::Lookups::new(0);
    let mut eval_steps = 0u64;
    let mut ready = heapsim::Mark::default();
    let checked = step_recorder.record(|| {
        let res = stmt::check_leaf_observed(&request, &export, &witness, &salt, &mut |event| {
            if event == CheckEvent::Ready {
                ready = heapsim::mark();
                stmt::pubenv::lookup::Lookups::take_with_steps(|_, _| {});
            }
            progress.follow(event);
        });
        stmt::pubenv::lookup::Lookups::take_with_steps(|_, steps| eval_steps = steps);
        res
    })?;
    eprintln!("leaf precheck passed");
    // Stop the model before the output below allocates.
    let stats = heapsim::stop();
    let (record, lists) = write_checked(&request, &checked);
    std::fs::write(dir.join(RECORD), record)?;
    std::fs::write(dir.join(LISTS), lists)?;
    println!(
        "{}",
        precheck::Estimate::of_with_steps(stats, ready, eval_steps).line()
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
    fn the_terminal_is_not_shown_the_units_of_a_leaf() {
        for (text, said) in [
            (
                "leaf 2 of 7: the file out/private/split/leaf-001147-001526/root.v3 is not",
                "leaf 2 of 7: the file out/private/split/leaf-*/root.v3 is not",
            ),
            ("leaf-000000-000001 leaf-1234567-1234568", "leaf-* leaf-*"),
            (
                "`pico-lean prove-leaf --leaf 2`: leaf-row-limit:5000, leaf-3, leaf-3-",
                "`pico-lean prove-leaf --leaf 2`: leaf-row-limit:5000, leaf-3, leaf-3-",
            ),
            ("", ""),
        ] {
            assert_eq!(without_units(text), said);
        }
        let dir = leaf_dir(Path::new("split"), &(1_000_000..1_000_017));
        assert_eq!(without_units(&dir.display().to_string()), "split/leaf-*");
    }

    #[test]
    fn a_leaf_directory_is_named_by_its_units() {
        let d = leaf_dir(Path::new("split"), &(3..17));
        assert_eq!(d, Path::new("split/leaf-000003-000017"));
    }

    #[cfg(unix)]
    #[test]
    fn the_directories_of_a_split_are_their_owners_alone() {
        use std::os::unix::fs::PermissionsExt;
        let root = std::env::temp_dir().join(format!("pico-lean-modes-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let mode = |dir: &Path| std::fs::metadata(dir).unwrap().permissions().mode() & 0o777;
        // A new directory, and one that was there with another mode.
        let split = root.join("split");
        private_dir(&split).unwrap();
        assert_eq!(mode(&split), 0o700);
        std::fs::set_permissions(&split, std::fs::Permissions::from_mode(0o775)).unwrap();
        private_dir(&split).unwrap();
        assert_eq!(mode(&split), 0o700);
        // A leaf's directory, as the leaf's check makes it: the child that is to run does
        // not exist, and the directory is there all the same.
        let children = Children {
            exe: root.join("no-such-program"),
            root: split.clone(),
            heap_limit: 0,
            limit: Duration::from_secs(1),
            corrupt: None,
        };
        let input = LeafInput {
            salt: [0; 32],
            request: vec![1],
            export: vec![2],
            witness: vec![3],
            export_ndjson: Vec::new(),
            decl_names: None,
        };
        assert!(children.run(&(0..2), &input).is_err());
        assert_eq!(mode(&leaf_dir(&split, &(0..2))), 0o700);
        std::fs::remove_dir_all(&root).unwrap();
    }

    #[test]
    fn a_leaf_is_checked_on_its_own_files_and_nothing_of_an_earlier_check_is_left() {
        let root = std::env::temp_dir().join(format!("pico-lean-stale-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let dir = leaf_dir(&root, &(4..6));
        std::fs::create_dir_all(&dir).unwrap();
        // What an earlier check and emulation of other units under this name left.
        for stale in [RECORD, LISTS, PROGRESS, COUNT, EXPORT] {
            std::fs::write(dir.join(stale), b"stale").unwrap();
        }
        let children = Children {
            exe: root.join("no-such-program"),
            root: root.clone(),
            heap_limit: 123_456,
            limit: Duration::from_secs(1),
            corrupt: None,
        };
        let input = LeafInput {
            salt: [9; 32],
            request: vec![1],
            export: vec![2, 2],
            witness: vec![3, 3, 3],
            export_ndjson: Vec::new(),
            decl_names: None,
        };
        // The child cannot be started. By then the leaf's input is written, and no result or
        // count of an earlier run is there to be taken for this one's.
        assert!(children.run(&(4..6), &input).is_err());
        for gone in [RECORD, LISTS, COUNT] {
            assert!(!dir.join(gone).exists(), "{gone}");
        }
        let read = read_input(&dir).unwrap();
        assert_eq!(read, [vec![9; 32], vec![1], vec![2, 2], vec![3, 3, 3]]);
        // The child is told the leaf guest's heap.
        let args: Vec<String> = children
            .child(&dir)
            .get_args()
            .map(|a| a.to_string_lossy().into_owned())
            .collect();
        let dir_name = dir.to_string_lossy().into_owned();
        assert_eq!(args, ["__leaf-precheck", dir_name.as_str(), "123456"]);
        std::fs::remove_dir_all(&root).unwrap();
    }

    #[test]
    fn a_stored_count_admits_its_own_input_at_its_chunk_size_and_tier_within_the_limit() {
        use GpuMemoryTier::{Tier24GB, Tier32GB};
        let dir = std::env::temp_dir().join(format!("pico-lean-count-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        for (name, bytes) in [SALT, REQUEST, EXPORT, WITNESS]
            .iter()
            .zip([b"s", b"r", b"e", b"w"])
        {
            std::fs::write(dir.join(name), bytes).unwrap();
        }
        let refusal = |chunk_log2, limit, tier| {
            count_before_proving(&dir, chunk_log2, limit, tier)
                .unwrap_err()
                .to_string()
        };
        // No count: the leaf was never run in the emulator.
        assert!(refusal(23, 2000, Tier32GB).contains("has no count"));
        // A line without a tier is a count for the 32 GB tier; the fields come in any order.
        let line = Counted::parse("cycles=7000000 chunks=2 rows=1500").unwrap();
        assert_eq!((line.cycles, line.chunks, line.rows), (7_000_000, 2, 1500));
        assert_eq!(line.tier, Tier32GB);
        let small = Counted::parse("rows=1500 gpu_mem=24 chunks=2 cycles=7000000").unwrap();
        assert_eq!(
            small,
            Counted {
                tier: Tier24GB,
                ..line
            }
        );
        assert_eq!(
            Counted::parse("cycles=7 chunks=2 rows=1 gpu_mem=32"),
            Some(Counted {
                cycles: 7,
                chunks: 2,
                rows: 1,
                tier: Tier32GB,
            })
        );
        assert!(Counted::parse("cycles=7000000 rows=1500").is_none());
        assert!(Counted::parse("cycles=7 chunks=2 rows=1 gpu_mem=16").is_none());
        assert!(Counted::parse("cycles=7 chunks=2 rows=1 gpu_mem=").is_none());
        let store = |tier: &str, input: &str| {
            let text =
                format!("cycles=7000000 chunks=2 rows=1500{tier} chunk_log2=23 input={input}\n");
            std::fs::write(dir.join(COUNT), text).unwrap();
        };
        let input = input_digest(&read_input(&dir).unwrap());
        store("", &input);
        assert_eq!(
            count_before_proving(&dir, 23, 1500, Tier32GB).unwrap(),
            line
        );
        // Over the limit, at another chunk size.
        assert!(refusal(23, 1499, Tier32GB).contains("1500 units of global rows"));
        assert!(refusal(22, 2000, Tier32GB).contains("another chunk size"));
        // For another tier: an error of its own kind, in both directions, and before the
        // limit is looked at.
        let mismatch = |limit, tier| {
            let error = count_before_proving(&dir, 23, limit, tier).unwrap_err();
            (
                error.downcast_ref::<TierMismatch>().copied(),
                error.to_string(),
            )
        };
        let (kind, message) = mismatch(1499, Tier24GB);
        assert_eq!(
            kind.unwrap(),
            TierMismatch {
                counted: Tier32GB,
                proving: Tier24GB
            }
        );
        assert_eq!(
            message,
            "the leaf's global rows were counted for cards of the 32 GB tier, and this machine \
             proves at the 24 GB tier: the count depends on it"
        );
        store(" gpu_mem=32", &input);
        assert_eq!(
            count_before_proving(&dir, 23, 1500, Tier32GB).unwrap(),
            line
        );
        assert!(mismatch(2000, Tier24GB).0.is_some());
        store(" gpu_mem=24", &input);
        assert_eq!(
            count_before_proving(&dir, 23, 1500, Tier24GB).unwrap(),
            small
        );
        let (kind, _) = mismatch(2000, Tier32GB);
        assert_eq!(
            kind.unwrap(),
            TierMismatch {
                counted: Tier24GB,
                proving: Tier32GB
            }
        );
        // The other refusals are not of that kind.
        let over = count_before_proving(&dir, 23, 1499, Tier24GB).unwrap_err();
        assert!(over.downcast_ref::<TierMismatch>().is_none());
        store(" gpu_mem=16", &input);
        assert!(refusal(23, 2000, Tier32GB).contains("not readable"));
        // By another leaf program than the one this build holds; by this one.
        #[cfg(pico_lean_embedded_elf)]
        {
            store("", &format!("{input} leaf={}", "00".repeat(32)));
            assert!(refusal(23, 2000, Tier32GB).contains("another leaf program"));
            store("", &format!("{input} leaf={}", leaf_program().unwrap()));
            assert_eq!(
                count_before_proving(&dir, 23, 1500, Tier32GB).unwrap(),
                line
            );
        }
        // On another input.
        store("", &input);
        std::fs::write(dir.join(WITNESS), b"x").unwrap();
        assert!(refusal(23, 2000, Tier32GB).contains("another input"));
        // The digest tells the vectors apart, not only their bytes in a row.
        let split =
            |a: &[u8], b: &[u8]| input_digest(&[a.to_vec(), b.to_vec(), Vec::new(), Vec::new()]);
        assert_ne!(split(b"ab", b"c"), split(b"a", b"bc"));
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn the_emulation_child_is_told_the_tier_to_count_for() {
        // What the child is started with: `PICO_GPU_MEM`, in a spelling Pico reads as that
        // tier ("32gb" is the 32 GB tier, any other value the 24 GB one), whatever the
        // variable is in this process. `tests/leaf_emulate.rs` runs the child itself.
        let environment = |tier| {
            let emulated = Emulated::new(
                PathBuf::from("pico-lean"),
                PathBuf::from("split"),
                22,
                NonZeroUsize::new(3).unwrap(),
                NonZeroUsize::MIN,
                tier,
            );
            let child = emulated.child(Path::new("split/leaf-000000-000001"), None);
            let args: Vec<String> = child
                .get_args()
                .map(|a| a.to_string_lossy().into_owned())
                .collect();
            assert_eq!(
                args,
                ["__leaf-emulate", "split/leaf-000000-000001", "22", "3"]
            );
            let capped = emulated.child(Path::new("split/leaf-000000-000001"), Some(2_000));
            let capped_args: Vec<String> = capped
                .get_args()
                .map(|a| a.to_string_lossy().into_owned())
                .collect();
            assert_eq!(
                capped_args,
                [
                    "__leaf-emulate",
                    "split/leaf-000000-000001",
                    "22",
                    "3",
                    "--stop-over",
                    "2000"
                ]
            );
            let set: Vec<(String, Option<String>)> = child
                .get_envs()
                .map(|(k, v)| {
                    let value = v.map(|v| v.to_string_lossy().into_owned());
                    (k.to_string_lossy().into_owned(), value)
                })
                .collect();
            set
        };
        // With it, as every child, the id of the process that starts it.
        let variable = |value: &str| {
            vec![
                ("PICO_GPU_MEM".to_string(), Some(value.to_string())),
                (
                    precheck::PARENT_VAR.to_string(),
                    Some(std::process::id().to_string()),
                ),
            ]
        };
        assert_eq!(environment(GpuMemoryTier::Tier32GB), variable("32gb"));
        assert_eq!(environment(GpuMemoryTier::Tier24GB), variable("24gb"));
        assert_eq!(
            tier_of_gb(tier_gb(GpuMemoryTier::Tier24GB)),
            Some(GpuMemoryTier::Tier24GB)
        );
        assert_eq!(
            tier_of_gb(tier_gb(GpuMemoryTier::Tier32GB)),
            Some(GpuMemoryTier::Tier32GB)
        );
        assert_eq!(tier_of_gb(16), None);
    }

    #[test]
    fn binary_slicer_matches_ndjson_roundtrip_and_decl_names() {
        let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../guest/statement/tests");
        for (rel, priv_prefix, target) in [
            ("split/Chain.ndjson", "Priv.", "Priv.goal"),
            ("split/Str.ndjson", "Priv.", "Priv.goal"),
            ("upstream/staged_containers.ndjson", "Staged.", "Staged.c"),
        ] {
            let raw = std::fs::read(dir.join(rel)).unwrap();
            let ef = stmt::parse_export(&raw).unwrap();
            let a = stmt::canon::Analysis::new(&ef).unwrap();
            let mut leaves = Vec::new();
            for &(s, e, digest) in &a.units {
                if !(s..e).any(|i| a.names[i].starts_with(priv_prefix)) {
                    for i in s..e {
                        leaves.push(stmt::EnvLeaf {
                            name: a.names[i].clone(),
                            key: a.keys[i].clone(),
                            digest,
                            axioms_ok: true,
                        });
                    }
                }
            }
            let tree = PublicEnvTree::new(leaves).unwrap();
            let guest_export = stmt::pubenv::prune_for_guest(&raw, &tree).unwrap().export;
            let privs = stmt::pubenv::private_units(&guest_export, &tree).unwrap();
            let req = GuestRequest {
                target: target.into(),
                axiom_whitelist: vec![],
                public_env_root: tree.root(),
            };
            let slicer = stmt::pubenv::LeafSlicer::new(&guest_export, &tree).unwrap();
            let empty_wanted: HashSet<Vec<u8>> = HashSet::new();
            for cut in 1..privs.len() {
                for range in [0..cut, cut..privs.len()] {
                    for wanted in [None, Some(&empty_wanted)] {
                        let via_ndjson =
                            LeafInput::build(&guest_export, &tree, &req, range.clone(), wanted)
                                .unwrap();
                        let via_bin =
                            LeafInput::build_from_slicer(&slicer, &req, range.clone(), wanted)
                                .unwrap();
                        assert_eq!(via_bin.request, via_ndjson.request, "{rel} {range:?}");
                        assert_eq!(via_bin.export, via_ndjson.export, "{rel} {range:?}");
                        assert_eq!(via_bin.witness, via_ndjson.witness, "{rel} {range:?}");
                        let mut idx = 0u64;
                        while let Some(expected_name) = via_ndjson.name_at(idx) {
                            assert_eq!(
                                via_bin.name_at(idx).as_deref(),
                                Some(expected_name.as_str()),
                                "{rel} {range:?} decl {idx}"
                            );
                            idx += 1;
                        }
                        assert_eq!(via_bin.name_at(idx), None);
                    }
                }
            }
        }
    }

    #[test]
    fn count_before_proving_with_input_matches_disk_check_and_parses_stopped_over() {
        use pico_vm::emulator::riscv::record::GpuMemoryTier::Tier32GB;

        let line = "cycles=12345 chunks=2 rows=9876 gpu_mem=32 stopped_over=true";
        let parsed = Counted::parse(line).unwrap();
        assert_eq!(parsed.cycles, 12345);
        assert_eq!(parsed.chunks, 2);
        assert_eq!(parsed.rows, 9876);
        assert_eq!(field(line, "stopped_over"), Some("true"));

        let tmp = tempfile::tempdir().unwrap();
        let dir = tmp.path();
        std::fs::write(dir.join(SALT), [1u8; 32]).unwrap();
        std::fs::write(dir.join(REQUEST), b"req").unwrap();
        std::fs::write(dir.join(EXPORT), b"exp").unwrap();
        std::fs::write(dir.join(WITNESS), b"wit").unwrap();
        let input = read_input(dir).unwrap();
        let leaf_tag = leaf_program().map_or(String::new(), |h| format!(" leaf={h}"));
        std::fs::write(
            dir.join(COUNT),
            format!(
                "cycles=100 chunks=1 rows=500 gpu_mem=32 chunk_log2=23 input={}{leaf_tag}\n",
                input_digest(&input)
            ),
        )
        .unwrap();

        let from_disk = count_before_proving(dir, 23, 1000, Tier32GB).unwrap();
        let from_mem = count_before_proving_with_input(dir, &input, 23, 1000, Tier32GB).unwrap();
        assert_eq!(from_disk, from_mem);

        let mut tampered = input.clone();
        tampered[2].push(0xff);
        let err = count_before_proving_with_input(dir, &tampered, 23, 1000, Tier32GB).unwrap_err();
        assert!(format!("{err:#}").contains("another input"), "{err:#}");
    }
}
