//! The global row count: Pico's limit on the cross-chunk rows of one run, the precheck's estimate
//! of a run's count, and the exact count from an emulation.
//!
//! Memory carried from one chunk to another and syscalls handed to precompile chunks go through
//! one lookup argument that spans the run (Pico's global LogUp). Its soundness needs fewer rows
//! than the field has elements. So every record of a run (a chunk, or the memory and precompile
//! records split off it) has a share of them, fixed by the heights its tables are proved at, and
//! the root of every proof refuses a run whose shares add up to more than [`LIMIT`]. The limit
//! follows from the field's order: no prover setting changes it.

use std::{
    collections::BTreeMap,
    num::NonZeroUsize,
    panic::AssertUnwindSafe,
    sync::{
        atomic::{AtomicU64, Ordering},
        mpsc, Condvar, Mutex,
    },
};

use pico_mle_core::config::{riscv_params_with_128_bits_security, SystemParams};
use pico_prover::ProveError;
use pico_vm::{
    compiler::riscv::compiler::{Compiler, SourceType},
    configs::stark_config::KoalaBearPoseidon2,
    emulator::{
        opts::{EmulatorOpts, ReplayWorkers, SnapshotMainMode},
        record::RecordBehavior,
        riscv::{
            chunk_split::{event_limit_scale, event_limits_off},
            emulator::EmulationError,
            record::EmulationRecord,
            syscalls::SyscallCode,
        },
        stdin::EmulatorStdin,
    },
    instances::chiptype::riscv_chiptype::RiscvChipType,
    machine::chip::{ChipBehavior, MetaChip},
    mle::{
        ledger,
        machine::{
            global_logup,
            riscv::{self, air_id_for, air_name, CatchAllShape, EmulateError, Kb},
            shape::{is_core_canonical, is_core_catch_all, select_riscv_shape, MLE_MIN_LOG_HEIGHT},
        },
    },
    primitives::consts::MAX_LOG_NUMBER_OF_CHUNKS,
    proverchain::riscv::{check_pipeline_ahead, max_pipeline_workers},
};

/// The most the shares of one run may add up to, in Pico's unit of 1024 rows: 2,076,672.
pub const LIMIT: u64 = global_logup::MAX_COUNT;

/// `count` as a share of `limit`, for display: `0.04%`, `1.2%`, `118%`.
pub fn percent(count: u64, limit: u64) -> String {
    let p = count as f64 * 100.0 / limit as f64;
    if p < 0.095 {
        format!("{p:.2}%")
    } else if p < 99.95 {
        format!("{p:.1}%")
    } else {
        format!("{p:.0}%")
    }
}

/// How many global rows a guest program's run takes, per unit of what the precheck measures:
/// one set of constants per guest program.
///
/// The share of a chunk is that of the whitelist shape it is padded to, which follows the
/// chunk's instruction mix and not the memory it touches, and the cycle prediction has an error
/// of its own. So the constants are the extremes over measured runs, not a fit through them.
#[derive(Clone, Copy, Debug)]
pub struct Model {
    /// Units per million predicted cycles at chunks of 2^23 instructions: the lowest and the
    /// highest over the measured runs, with margin.
    pub per_million_cycles: (f64, f64),
    /// The same at chunks of 2^22 instructions, which end sooner and take other shapes.
    pub per_million_cycles_small_chunks: (f64, f64),
    /// What the high end allows on top for a run of a few chunks: a last chunk that is nearly
    /// empty still takes a whole shape's share, and so do the memory and precompile records.
    pub fixed: u64,
}

/// The conservative range for nanoda and leaf runs in the emulator. The upper bounds retain
/// the earlier calibration's margin and are checked against current default-guest runs at both
/// chunk sizes. The lower bounds allow for the recalibrated cycle estimate of reduction-heavy
/// runs. Very large numeral arithmetic can take fewer rows than the lower estimate.
pub const NANODA_GUEST: Model = Model {
    per_million_cycles: (60.0, 296.0),
    per_million_cycles_small_chunks: (85.0, 391.0),
    fixed: 3000,
};

/// Row-packing model for [`crate::cutter::CostModel::default`] when host `TypeChecker::eval`
/// steps are recorded. Unlike single-run [`NANODA_GUEST`] (whose upper bound must safely admit
/// 1-chunk uncounted runs without emulation), every split leaf is verified in the emulator
/// before proving and automatically re-cut if it exceeds [`LIMIT`]. Calibrated across the 29
/// measured Mathlib split leaves of `elliptic-logarithm-search` (`120..190` global rows per
/// million predicted cycles) so multi-Gcycle leaves pack to ~65-88% of [`LIMIT`] instead of
/// ~43%.
pub const NANODA_SPLIT_LEAF: Model = Model {
    per_million_cycles: (60.0, 192.0),
    per_million_cycles_small_chunks: (85.0, 252.0),
    fixed: 3000,
};

/// The precheck's estimate of a run's global row count: a band, in the unit of [`LIMIT`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Estimate {
    pub low: u64,
    pub high: u64,
}

/// Where an estimate stands against the limit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outlook {
    /// Even the high end is within the limit.
    Fits,
    /// The limit is inside the band.
    Unsure,
    /// Even the low end is over the limit.
    Over,
}

impl Model {
    /// The band for a run of `predicted_cycles`, at chunks of `2^chunk_log2` instructions, whose
    /// check takes `heap_peak` bytes of guest heap. The heap raises the high end by the rows of
    /// the memory records that end a run: one for every 8-byte word the run touched.
    pub fn estimate(&self, predicted_cycles: u64, heap_peak: u64, chunk_log2: u8) -> Estimate {
        let (low, high) = if chunk_log2 <= 22 {
            self.per_million_cycles_small_chunks
        } else {
            self.per_million_cycles
        };
        let cycles = predicted_cycles as f64 / 1e6;
        Estimate {
            low: (cycles * low) as u64,
            high: self.fixed + heap_peak / 8 / 1024 + (cycles * high).ceil() as u64,
        }
    }
}

impl Estimate {
    pub fn outlook(&self, limit: u64) -> Outlook {
        if self.low > limit {
            Outlook::Over
        } else if self.high > limit {
            Outlook::Unsure
        } else {
            Outlook::Fits
        }
    }

    /// The band as shares of `limit`: `0.04% to 0.07%`, `61% to 159%`.
    pub fn of_limit(&self, limit: u64) -> String {
        format!(
            "{} to {}",
            percent(self.low, limit),
            percent(self.high, limit)
        )
    }
}

/// What one run of the guest in the emulator did. Nothing here is proved.
pub struct Executed {
    /// The bytes the guest committed, in commit order.
    pub committed_bytes: Vec<u8>,
    /// The emulator's final global clock.
    pub cycles: u64,
    /// How many chunks the run took.
    pub chunks: u32,
    /// The run's global row count in the unit of [`LIMIT`], as its proof would publish it. The
    /// error names a record that has no shape the prover accepts.
    pub rows: Result<u64, String>,
    /// Whether the guest ran to its end. `false` for a run that was stopped because its count
    /// had passed the limit it was given: `rows` is then what was counted until the stop, a
    /// lower bound over that limit, `chunks` the chunks counted until then, and nothing is
    /// known of the cycles or of what the guest would have committed.
    pub complete: bool,
}

/// What stops the emulation of a run whose count has passed its limit: unwound from the
/// emulator's callback, which has no other way to end the run, and caught in [`execute`].
struct PassedTheLimit;

/// Every emulator option of a whitelist-mode prover, as Pico's SDK states them for
/// `ProverBuilder::execute_chunked`. They decide where chunks end, and so the count:
/// `tests::chunks_as_the_sdk_does` holds them to the SDK's. Whatever else in this crate runs
/// the emulator itself takes them from here, so that there is one copy to hold.
pub(crate) fn emulator_opts(chunk_size: u32) -> EmulatorOpts {
    EmulatorOpts {
        chunk_size,
        chunk_batch_size: 1,
        max_cycles: Some(u64::from(chunk_size) * (2 << MAX_LOG_NUMBER_OF_CHUNKS)),
        cycle_tracker: false,
        cost_estimator: false,
        snapshot_main: SnapshotMainMode::Interpreter,
        replay_workers: ReplayWorkers::Interpreter,
        // Whitelist mode: a chunk closes while a row of the core ladder still holds it.
        ladder_fit: true,
    }
}

/// Host memory allowed for one emulated run with one replay worker, in GiB: its snapshot and
/// replay emulators plus the records its shaping counters hold. Measured on an 11.2G-cycle leaf
/// (`1,331` chunks), 4 replay workers peak at `5.14 GiB` RSS (`6.92 GiB` at 8 workers), so
/// `8 + (workers - 1)` GiB (`11 GiB` at 4 workers) keeps over 2x headroom per active leaf.
pub const BASE_EMULATION_GIB: u64 = 8;

/// Extra host memory allowed for each additional replay worker of a run (`workers - 1`), in GiB:
/// one active snapshot memory and one in-flight `EmulationRecord`.
pub const EXTRA_WORKER_GIB: u64 = 1;

/// Opt-in cross-check variable: when set to a non-empty value other than `"0"`, every
/// counter-shaped record is also shaped via `riscv::shape_record` on a clone so any height or
/// global-row mismatch fails the count. Use on a large multi-chunk leaf when upgrading Pico.
pub const VERIFY_FAST_SHAPE_ENV: &str = "PICO_LEAN_VERIFY_FAST_SHAPE";

/// Most replay workers assigned to one run when automatic thread planning sizes it: measured on an
/// 11.2G-cycle leaf (`1,331` chunks), 4 replay workers saturate the single interpreted-AOT
/// snapshot thread (`3m 54.5s`, `5.14 GiB` RSS vs `3m 56.3s`, `6.92 GiB` RSS at 8 workers).
const MAX_AUTO_REPLAY_WORKERS: usize = 4;

/// Target replay workers per leaf when several leaves are counted concurrently on a multi-core
/// machine: paired with 1 snapshot thread (~5 active CPU threads per leaf; counter-derived
/// record shaping takes microseconds per chunk without cloning or extra-record generation).
const MULTI_LEAF_TARGET_WORKERS: usize = 4;

/// Host memory budget for one emulated run with `workers` replay workers, in GiB.
pub const fn emulation_gib(workers: usize) -> u64 {
    BASE_EMULATION_GIB + EXTRA_WORKER_GIB * (workers.saturating_sub(1) as u64)
}

/// Concurrency and per-run thread split for exact global-row counting on the snapshot pipeline.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EmulationPlan {
    /// Runs in the emulator at once.
    pub at_once: NonZeroUsize,
    /// Replay workers per run (`emulate_with_pipeline_streaming`).
    pub workers: NonZeroUsize,
    /// Record-shaping threads per run (`share`).
    pub counters: NonZeroUsize,
}

/// Plan `(at_once, workers, counters)` across `total_threads` and `mem_gib` (`0` when host RAM
/// could not be read: conservatively runs 1 emulation at a time), capped at `leaf_cap` runs and
/// this host's `max_pipeline_workers()`.
///
/// Row counting deliberately does not read `--emulation-workers`: that flag sizes Pico's prover
/// pipeline, whereas a single interpreted-AOT snapshot thread during row counting saturates at 4
/// replay workers and larger per-leaf worker teams only reduce leaf-level concurrency.
pub fn plan_emulations(total_threads: usize, mem_gib: u64, leaf_cap: usize) -> EmulationPlan {
    plan_emulations_for(total_threads, max_pipeline_workers(), mem_gib, leaf_cap)
}

fn plan_emulations_for(
    total_threads: usize,
    max_cores: usize,
    mem_gib: u64,
    leaf_cap: usize,
) -> EmulationPlan {
    let total_threads = total_threads.max(1);
    let leaf_cap = leaf_cap.clamp(1, crate::split::MOST_LEAVES_AT_ONCE);
    let max_cores = max_cores.max(1);
    if verify_fast_shape_enabled() {
        return plan_verified_emulations(total_threads, max_cores, mem_gib, leaf_cap);
    }
    let low_ram = mem_gib < 32;

    let cap = if low_ram { 2 } else { MAX_AUTO_REPLAY_WORKERS }.min(max_cores);
    let target = if leaf_cap == 1 {
        total_threads.saturating_sub(1).max(1)
    } else if total_threads > MULTI_LEAF_TARGET_WORKERS {
        MULTI_LEAF_TARGET_WORKERS
    } else {
        total_threads.saturating_sub(1).max(1)
    };
    let mut workers = target.clamp(1, cap);
    if mem_gib > 0 {
        while w_exceeds_mem(workers, mem_gib) {
            workers -= 1;
        }
    }

    // Each leaf keeps 1 snapshot thread and `workers` replay workers busy; counter-based shaping
    // takes < 1 ms per chunk, so 1..2 counter threads consume negligible CPU.
    let team = (workers + 1).max(1);
    let by_cpus = if leaf_cap == 1 || total_threads <= team {
        1
    } else {
        ((total_threads + team / 2) / team).max(1)
    };
    let by_mem = if mem_gib == 0 {
        1
    } else {
        (mem_gib / emulation_gib(workers).max(1)).max(1) as usize
    };
    let at_once = by_cpus.min(by_mem).min(leaf_cap).max(1);

    // When fewer leaves run at once than cores could feed (e.g. a 1..3-leaf split on a large
    // server, or memory-capped concurrency with spare headroom), let each active leaf use more
    // replay workers up to the snapshot-thread saturation cap.
    if !low_ram {
        let cap = MAX_AUTO_REPLAY_WORKERS.min(max_cores);
        let boost = (total_threads / at_once)
            .saturating_sub(1)
            .clamp(workers, cap);
        for candidate in (workers + 1..=boost).rev() {
            if (at_once as u64) * emulation_gib(candidate) <= mem_gib {
                workers = candidate;
                break;
            }
        }
    }

    let counters = if total_threads <= 1 {
        1
    } else {
        workers.clamp(1, 2)
    };

    EmulationPlan {
        at_once: NonZeroUsize::new(at_once).expect("at least 1"),
        workers: NonZeroUsize::new(workers).expect("at least 1"),
        counters: NonZeroUsize::new(counters).expect("at least 1"),
    }
}

fn w_exceeds_mem(workers: usize, mem_gib: u64) -> bool {
    workers > 1 && emulation_gib(workers) > mem_gib
}

fn verify_fast_shape_enabled() -> bool {
    std::env::var_os(VERIFY_FAST_SHAPE_ENV).is_some_and(|v| !v.is_empty() && v != "0")
}

/// Thread and RAM plan when `PICO_LEAN_VERIFY_FAST_SHAPE=1` also runs `riscv::shape_record` on
/// every record: `shape_record` clones and augments ~300 MiB records (~1.5 s CPU per chunk), so
/// each run gets enough shaping `counters` (>= 4x replay `workers`) to drain records faster than
/// replay workers emit them and keep `emulate_with_pipeline_streaming`'s scope bounded in RAM.
fn plan_verified_emulations(
    total_threads: usize,
    max_cores: usize,
    mem_gib: u64,
    leaf_cap: usize,
) -> EmulationPlan {
    const VERIFY_GIB_PER_LEAF: u64 = 24;
    let by_mem = if mem_gib == 0 {
        1
    } else {
        (mem_gib / VERIFY_GIB_PER_LEAF).max(1) as usize
    };
    let by_cpus = (total_threads / 10).max(1);
    let at_once = by_cpus.min(by_mem).min(leaf_cap).max(1);
    let per_leaf = (total_threads / at_once).max(1);
    let workers = if per_leaf >= 10 { 2.min(max_cores) } else { 1 };
    let counters = per_leaf.saturating_sub(workers + 1).clamp(1, 16);
    EmulationPlan {
        at_once: NonZeroUsize::new(at_once).expect("at least 1"),
        workers: NonZeroUsize::new(workers).expect("at least 1"),
        counters: NonZeroUsize::new(counters).expect("at least 1"),
    }
}

/// Run the guest in the emulator as a whitelist-mode prover does, and add up its records' shares
/// of the global row count, using `counters` replay workers and `counters` shaping threads.
pub fn execute(
    elf: &[u8],
    input: &[Vec<u8>],
    chunk_size: u32,
    counters: NonZeroUsize,
    stop_over: Option<u64>,
) -> Result<Executed, ProveError> {
    execute_with_workers(elf, input, chunk_size, counters, counters, stop_over)
}

/// Run the guest in Pico's snapshot pipeline (one interpreted-AOT snapshot thread + `workers`
/// replay workers, streaming records in chunk order to `counters` shaping threads) and add up
/// its records' shares of the global row count.
///
/// Both the snapshot pipeline (`DeferredSplit::AfterEveryChunk`) and the single-interpreter path
/// produce identical records in identical order; `tests::chunks_as_the_sdk_does` and
/// `tests::pipeline_matches_serial_interpreter_counts` hold them to each other and to the SDK.
///
/// `stop_over`: a limit after which nothing more is wanted of the run. Once the records
/// counted so far add up to more, the emulation is stopped and the result is not `complete`.
pub fn execute_with_workers(
    elf: &[u8],
    input: &[Vec<u8>],
    chunk_size: u32,
    workers: NonZeroUsize,
    counters: NonZeroUsize,
    stop_over: Option<u64>,
) -> Result<Executed, ProveError> {
    // The prover refuses both: they let a chunk's memory events outgrow its tables.
    if event_limits_off() || event_limit_scale() > 1.0 {
        return Err(ProveError::InconsistentOptions(
            "CHUNK_EVENT_LIMITS_OFF and CHUNK_EVENT_LIMIT_SCALE change where chunks end, and the \
             prover refuses them; unset them"
                .into(),
        ));
    }
    let program = Compiler::new(SourceType::RISCV, elf)
        .map_err(|e| ProveError::InvalidElf(e.to_string()))?
        .compile();
    let mut stdin = EmulatorStdin::new_builder::<KoalaBearPoseidon2>();
    for element in input {
        stdin.write_slice(element);
    }
    let stdin = stdin.finalize();

    let workers = NonZeroUsize::new(workers.get().min(max_pipeline_workers().max(1)))
        .expect("at least one worker");
    let snapshot_main = match pico_aot_runtime::register_interpreted() {
        Ok(()) => SnapshotMainMode::Aot,
        Err(_) => SnapshotMainMode::Interpreter,
    };
    let verify_fast_shape = verify_fast_shape_enabled();
    let mut opts = emulator_opts(chunk_size);
    opts.snapshot_main = snapshot_main;
    // When `PICO_LEAN_VERIFY_FAST_SHAPE=1` runs `riscv::shape_record` on every record, only use
    // the unbounded snapshot pipeline when there are >= 4 shaping counters per replay worker to
    // keep up with replay output; otherwise fall back to `emulate_with_opts_streaming`, which
    // backpressures directly on the bounded `records` channel.
    let use_pipeline = (!verify_fast_shape || counters.get() >= workers.get().saturating_mul(4))
        && check_pipeline_ahead(workers, &opts).is_ok();
    if !use_pipeline {
        opts.snapshot_main = SnapshotMainMode::Interpreter;
    }

    let chips = RiscvChipType::<Kb>::all_chips();
    let params = riscv_params_with_128_bits_security(riscv::DEFAULT_LOG_STACKED_HEIGHT);
    let shares = Mutex::new(Vec::new());
    // What the counters have added up so far, for the emulator to stop on.
    let so_far = AtomicU64::new(0);
    // Tracks uncounted in-flight records so an early-stop run (`stop_over.is_some()`) never
    // admits new records past busy counters before re-checking `so_far > limit`.
    let in_flight = (Mutex::new(0usize), Condvar::new());
    // Bounded buffer of `counters` records: overlaps emulation with `counters` concurrent
    // record-shaping threads while capping in-flight unshaped records in RAM.
    let (records, queue) = mpsc::sync_channel::<(usize, EmulationRecord)>(counters.get());
    let queue = Mutex::new(queue);
    let run = std::thread::scope(|scope| {
        for _ in 0..counters.get() {
            // Shaping a record is Pico's work: on a stack of the size its work needs.
            crate::threads::worker()
                .spawn_scoped(scope, || loop {
                    let next = queue.lock().unwrap().recv();
                    let Ok((index, record)) = next else { break };
                    let counted = (
                        index,
                        record.is_cpu_chunk,
                        share(&chips, &params, record, verify_fast_shape),
                    );
                    if let Ok(share) = &counted.2 {
                        so_far.fetch_add(*share, Ordering::Relaxed);
                    }
                    shares.lock().unwrap().push(counted);
                    if stop_over.is_some() {
                        let (lock, cvar) = &in_flight;
                        let mut active = lock.lock().unwrap();
                        *active = active.saturating_sub(1);
                        cvar.notify_one();
                    }
                })
                .expect("a row counter could not be started");
        }
        let mut index = 0;
        let run = std::panic::catch_unwind(AssertUnwindSafe(|| {
            let mut on_record = |record: EmulationRecord| {
                if let Some(limit) = stop_over {
                    let (lock, cvar) = &in_flight;
                    let mut active = lock.lock().unwrap();
                    while *active >= counters.get() && so_far.load(Ordering::Relaxed) <= limit {
                        active = cvar.wait(active).unwrap();
                    }
                    if so_far.load(Ordering::Relaxed) > limit {
                        drop(active);
                        // Not a panic: no hook runs, and `catch_unwind` below takes it.
                        std::panic::resume_unwind(Box::new(PassedTheLimit));
                    }
                    *active += 1;
                }
                index += 1;
                // A counter that panicked is gone; the others still take records.
                let _ = records.send((index, record));
            };
            if use_pipeline {
                riscv::emulate_with_pipeline_streaming(
                    program,
                    &stdin,
                    opts,
                    workers,
                    &mut on_record,
                )
            } else {
                riscv::emulate_with_opts_streaming(program, &stdin, opts, &mut on_record)
            }
        }));
        drop(records);
        run
    });
    // `None`: the run was stopped over its limit, and did not end.
    let run = match run {
        Err(payload) if payload.is::<PassedTheLimit>() => {
            if use_pipeline {
                ledger::drop_records(Vec::new());
            }
            None
        }
        run => {
            let out = run
                .map_err(|payload| ProveError::EmulationAborted(panic_message(&*payload)))?
                .map_err(|e| match e {
                    EmulateError::Emulation(EmulationError::UnsupportedSyscall(code)) => {
                        ProveError::UnsupportedSyscall {
                            code,
                            name: SyscallCode::try_from_u32(code)
                                .map_or_else(|| "unrecognised".to_string(), |c| format!("{c:?}")),
                        }
                    }
                    e => ProveError::Emulate(e),
                })?;
            if use_pipeline {
                ledger::drop_records(Vec::new());
            }
            Some(out)
        }
    };

    let mut shares = shares.into_inner().unwrap();
    shares.sort_unstable_by_key(|(index, ..)| *index);
    let mut rows = Ok(0u64);
    let mut chunks_counted = 0u32;
    // One line per record, to stderr, which the caller points at the private log.
    for (index, is_chunk, share) in shares {
        let kind = if is_chunk {
            chunks_counted += 1;
            "chunk"
        } else {
            "memory or precompile record"
        };
        match (share, &mut rows) {
            (Ok(share), Ok(total)) => {
                *total += share;
                eprintln!("global row count: record {index} ({kind}) adds {share}, total {total}");
            }
            (Err(why), Ok(_)) => rows = Err(format!("record {index} ({kind}): {why}")),
            (_, Err(_)) => {}
        }
    }
    Ok(match run {
        Some(run) => Executed {
            committed_bytes: run.committed_bytes,
            cycles: run.cycles,
            chunks: run.chunks,
            rows,
            complete: true,
        },
        None => {
            eprintln!("global row count: over the limit given, the run was stopped here");
            Executed {
                committed_bytes: Vec::new(),
                cycles: 0,
                chunks: chunks_counted,
                rows,
                complete: false,
            }
        }
    })
}

/// A record's share of the global row count: the whitelist shape the prover pins it to, then
/// Pico's count over that shape's heights.
///
/// Computed directly from the record's execution-history counters (matching Pico's GPU preparer
/// `select_shape_from_counter` / `MLE_SHAPE_CROSSCHECK` without cloning the 300 MiB record or
/// running the host extra-record pass); falls back to `riscv::shape_record` only for non-CPU
/// deferred records in non-`cuda` builds. Pico panics on a record no provable shape holds; the
/// panic's message is the error.
fn share(
    chips: &[MetaChip<Kb, RiscvChipType<Kb>>],
    params: &SystemParams,
    mut record: EmulationRecord,
    verify_fast_shape: bool,
) -> Result<u64, String> {
    std::panic::catch_unwind(AssertUnwindSafe(|| -> Result<u64, String> {
        if let Some(shape) = &record.shape {
            return Ok(share_of_shape(params, |chip| {
                shape.inner.get(chip).copied()
            }));
        }
        if let Some(natural) = fast_natural_heights(&record) {
            let selected = select_shape_without_cloning(chips, &record, &natural);
            let fast = share_of_shape(params, |chip| {
                selected
                    .iter()
                    .find(|(name, _)| name == chip)
                    .map(|(_, h)| *h)
            });
            if verify_fast_shape {
                let mut check = record;
                riscv::shape_record(chips, &mut check);
                let shape = check.shape.as_ref().expect("shape_record sets the shape");
                let slow = share_of_shape(params, |chip| shape.inner.get(chip).copied());
                let fast_map: BTreeMap<&str, usize> =
                    selected.iter().map(|(k, v)| (k.as_str(), *v)).collect();
                let slow_map: BTreeMap<&str, usize> =
                    shape.inner.iter().map(|(k, v)| (k.as_str(), *v)).collect();
                if fast != slow || fast_map != slow_map {
                    return Err(format!(
                        "fast shape (share={fast}, shape={fast_map:?}) disagrees with \
                         shape_record (share={slow}, shape={slow_map:?}) on cpu_chunk={}",
                        check.is_cpu_chunk
                    ));
                }
            }
            return Ok(fast);
        }
        riscv::shape_record(chips, &mut record);
        let shape = record.shape.as_ref().expect("shape_record sets the shape");
        Ok(share_of_shape(params, |chip| {
            shape.inner.get(chip).copied()
        }))
    }))
    .map_err(|payload| panic_message(&*payload))?
}

fn fast_natural_heights(record: &EmulationRecord) -> Option<BTreeMap<String, usize>> {
    #[cfg(feature = "cuda")]
    {
        if record.is_cpu_chunk && record.history.is_none() {
            return None;
        }
        let counter = pico_vm::instances::preparer::precompute_event_size::<Kb>(record);
        Some(pico_vm::mle::machine::shape::mle_natural_heights_from_counter(record, &counter))
    }
    #[cfg(not(feature = "cuda"))]
    {
        use pico_vm::{
            chips::chips::riscv_memory::{
                copy::event::MemoryCopyEvent, local::traces::local_mem_global_events,
            },
            emulator::riscv::{history_fill::DerivedRows, syscalls::precompiles::PrecompileEvent},
            instances::compiler::shapes::riscv_shape::precompile_kind_rows,
            primitives::consts::{
                ADD_DATAPAR, BITWISE_DATAPAR, DIVREM_DATAPAR, LOCAL_MEMORY_DATAPAR, LT_DATAPAR,
                MEMORY_RW_DATAPAR, MUL_DATAPAR, SLL_DATAPAR, SR_DATAPAR, SUB_DATAPAR,
            },
        };
        if !record.is_cpu_chunk {
            let init_len = record.memory_initialize_events.len();
            let fin_len = record.memory_finalize_events.len();
            if (init_len > 0 || fin_len > 0) && record.precompile_events.is_empty() {
                let mut out = BTreeMap::new();
                if init_len > 0 {
                    out.insert("MemoryInitialize".to_string(), init_len);
                }
                if fin_len > 0 {
                    out.insert("MemoryFinalize".to_string(), fin_len);
                }
                out.insert(
                    "Global".to_string(),
                    record.global_lookup_events.len() + init_len + fin_len,
                );
                return Some(out);
            }
            if init_len > 0 || fin_len > 0 {
                return None;
            }
            let total_precompiles: usize =
                record.precompile_events.events.values().map(Vec::len).sum();
            for (kind, control, code) in [
                (
                    "ShaCompress",
                    "ShaCompressControl",
                    SyscallCode::SHA_COMPRESS,
                ),
                ("ShaExtend", "ShaExtendControl", SyscallCode::SHA_EXTEND),
            ] {
                let Some(events) = record.precompile_events.get_events(code) else {
                    continue;
                };
                if events.is_empty() || events.len() != total_precompiles {
                    continue;
                }
                let mut local_mem_events = 0usize;
                let mut local_global = 0usize;
                for (_, ev) in events {
                    let accesses = match ev {
                        PrecompileEvent::ShaCompress(e) => e.local_mem_access.as_slice(),
                        PrecompileEvent::ShaExtend(e) => e.local_mem_access.as_slice(),
                        _ => return None,
                    };
                    local_mem_events += accesses.len();
                    local_global +=
                        local_mem_global_events(accesses.iter(), &record.program.memory_image);
                }
                let mut out = BTreeMap::new();
                out.insert(control.to_string(), events.len());
                out.insert(kind.to_string(), precompile_kind_rows(kind, events.len()));
                out.insert("SyscallPrecompile".to_string(), events.len());
                out.insert(
                    "MemoryLocal".to_string(),
                    local_mem_events.div_ceil(LOCAL_MEMORY_DATAPAR),
                );
                out.insert(
                    "Global".to_string(),
                    record.global_lookup_events.len() + local_global + events.len(),
                );
                return Some(out);
            }
            return None;
        }
        if !record.precompile_events.is_empty() {
            return None;
        }
        let history = record.history.as_ref()?;
        let header = DerivedRows::of(history, &record.program);
        let lists = &history.chip_steps;
        let local = record.cpu_local_memory_access.len();
        let memory_copy_rows: usize = record
            .memory_copy_events
            .iter()
            .map(MemoryCopyEvent::rows)
            .sum();
        let global_lookups = record.global_lookup_events.len()
            + record.memory_initialize_events.len()
            + record.memory_finalize_events.len()
            + local_mem_global_events(
                record.cpu_local_memory_access.iter(),
                &record.program.memory_image,
            )
            + history.syscalls.len();
        Some(
            [
                ("Cpu", history.steps.len()),
                ("DivRem", lists.divrem.len().div_ceil(DIVREM_DATAPAR)),
                (
                    "Add",
                    (header.add as usize + header.divrem_add as usize).div_ceil(ADD_DATAPAR),
                ),
                ("Sub", (header.sub as usize).div_ceil(SUB_DATAPAR)),
                ("Addw", (header.addw as usize).div_ceil(ADD_DATAPAR)),
                ("Subw", (header.subw as usize).div_ceil(SUB_DATAPAR)),
                ("Bitwise", lists.bitwise.len().div_ceil(BITWISE_DATAPAR)),
                ("Mul", lists.mul.len().div_ceil(MUL_DATAPAR)),
                ("ShiftRight", lists.shift_right.len().div_ceil(SR_DATAPAR)),
                ("ShiftLeft", lists.shift_left.len().div_ceil(SLL_DATAPAR)),
                (
                    "LessThan",
                    (lists.lt.len() + lists.branch.len()).div_ceil(LT_DATAPAR),
                ),
                ("MemoryLocal", local.div_ceil(LOCAL_MEMORY_DATAPAR)),
                (
                    "MemoryReadWrite",
                    lists.memory.len().div_ceil(MEMORY_RW_DATAPAR),
                ),
                ("MemoryUnaligned", history.unaligned.len()),
                ("Global", global_lookups),
                ("SyscallRiscv", history.syscalls.len()),
                ("Ecall", lists.ecall.len()),
            ]
            .into_iter()
            .chain((memory_copy_rows > 0).then_some(("MemoryCopy", memory_copy_rows)))
            .map(|(name, rows)| (name.to_string(), rows))
            .collect(),
        )
    }
}

fn select_shape_without_cloning(
    chips: &[MetaChip<Kb, RiscvChipType<Kb>>],
    record: &EmulationRecord,
    natural: &BTreeMap<String, usize>,
) -> Vec<(String, usize)> {
    let present: Vec<String> = chips
        .iter()
        .filter(|chip| {
            let name = chip.name();
            air_id_for(&name).is_some()
                && ((record.is_cpu_chunk && is_core_canonical(&name)) || chip.is_active(record))
        })
        .map(|chip| chip.name())
        .collect();
    let selected = select_riscv_shape(&present, natural, record.is_cpu_chunk);
    let refuses_catch_all =
        cfg!(feature = "cuda") || !std::env::var("MLE_FORCE_CATCH_ALL").is_ok_and(|v| v == "1");
    if record.is_cpu_chunk && is_core_catch_all(&selected) && refuses_catch_all {
        let natural = natural
            .iter()
            .map(|(name, rows)| format!("{name}={rows}"))
            .collect::<Vec<_>>()
            .join(" ");
        panic!(
            "{}",
            CatchAllShape {
                chunk: record.chunk_index(),
                natural,
            }
        );
    }
    selected
}

/// The share of a record proved at the given log height per chip:
/// `RiscvMachine::chunk_global_row_count`, which Pico compiles only in a `cuda` build.
fn share_of_shape(params: &SystemParams, log_height: impl Fn(&str) -> Option<usize>) -> u64 {
    global_logup::chunk_count(params, |air| {
        Some(log_height(air_name(air)?)?.max(MLE_MIN_LOG_HEIGHT))
    })
}

fn panic_message(payload: &(dyn std::any::Any + Send)) -> String {
    payload
        .downcast_ref::<&str>()
        .map(|message| message.to_string())
        .or_else(|| payload.downcast_ref::<String>().cloned())
        .unwrap_or_else(|| "a panic with a non-string payload".into())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn params() -> SystemParams {
        riscv_params_with_128_bits_security(riscv::DEFAULT_LOG_STACKED_HEIGHT)
    }

    fn share_at(shape: &[(&str, usize)]) -> u64 {
        share_of_shape(&params(), |chip| {
            shape
                .iter()
                .find(|(name, _)| *name == chip)
                .map(|(_, h)| *h)
        })
    }

    #[test]
    fn the_limit_is_picos() {
        assert_eq!(LIMIT, 2_076_672);
    }

    #[test]
    fn a_shape_has_the_share_pico_counts() {
        // A chunk: 4 sends and 4 receives a local-memory row, one send a syscall row.
        assert_eq!(
            share_at(&[("MemoryLocal", 18), ("SyscallRiscv", 18), ("Cpu", 23)]),
            1280
        );
        assert_eq!(share_at(&[("MemoryLocal", 16), ("SyscallRiscv", 19)]), 768);
        // A precompile record: the precompile's syscall rows are receives.
        assert_eq!(
            share_at(&[("MemoryLocal", 18), ("SyscallPrecompile", 14)]),
            1040
        );
        // A memory record: initialize rows send, finalize rows receive; the larger side counts.
        assert_eq!(
            share_at(&[("MemoryInitialize", 16), ("MemoryFinalize", 19)]),
            512
        );
        assert_eq!(
            share_at(&[("MemoryInitialize", 19), ("MemoryFinalize", 16)]),
            512
        );
        // No table is proved below 2^4 rows, and a record's share is at least one unit.
        assert_eq!(share_at(&[("MemoryFinalize", 0)]), 1);
        assert_eq!(share_at(&[("MemoryFinalize", 11)]), 2);
        // One side never counts more than the rows of the record's Global table, 2^22.
        assert_eq!(share_at(&[("MemoryLocal", 22), ("SyscallRiscv", 20)]), 4096);
        // Tables that put nothing on the Global bus count nothing.
        assert_eq!(share_at(&[("Cpu", 23), ("MemoryReadWrite", 22)]), 0);
    }

    #[test]
    fn an_estimate_is_a_band_around_the_cycles_and_the_heap() {
        let model = Model {
            per_million_cycles: (100.0, 250.0),
            per_million_cycles_small_chunks: (150.0, 400.0),
            fixed: 3000,
        };
        let band = |low, high| Estimate { low, high };
        assert_eq!(model.estimate(0, 0, 23), band(0, 3000));
        assert_eq!(model.estimate(2_000_000_000, 0, 23), band(200_000, 503_000));
        // The chunk size picks the constants.
        assert_eq!(model.estimate(2_000_000_000, 0, 22), band(300_000, 803_000));
        // 1 GiB of heap is 2^27 words, one finalize row each: 2^17 units on the high end.
        assert_eq!(
            model.estimate(2_000_000_000, 1 << 30, 23),
            band(200_000, 503_000 + (1 << 17))
        );
    }

    /// Runs: (cycles the native check predicts, guest heap in MiB, global row count).
    type Runs = &'static [(u64, u64, u64)];

    /// Leaves and single runs in the emulator at chunks of 2^23, then at 2^22.
    const MEASURED: [Runs; 2] = [
        &[
            (56_100_000, 1, 15_080),
            (1_000_000, 0, 786),
            (2_500_000, 0, 1_416),
            (5_500_000, 0, 2_056),
            (25_900_000, 0, 5_984),
            (37_100_000, 1, 10_488),
            (39_900_000, 1, 9_976),
            (79_000_000, 2, 16_145),
            (115_100_000, 4, 27_224),
            (163_800_000, 1, 24_592),
            (131_900_000, 3, 33_666),
            (578_500_000, 12, 59_224),
            (463_712_901, 13, 38_536), // Current guest, deep_term (with eval_steps).
            (1_166_600_000, 1, 130_848),
            (8_722_285_514, 622, 1_510_624), // Mathlib leaf 2 (heaviest reduction leaf).
            (16_081_600_000, 13, 1_563_840),
            (2_416_200_000, 13, 447_184),
            (3_589_800_000, 57, 701_724),
            (10_060_000_000, 73, 1_958_253),
            (12_287_200_000, 11, 1_975_040),
        ],
        &[
            (56_100_000, 1, 19_928),
            (1_000_000, 0, 786),
            (12_300_000, 0, 5_152),
            (37_100_000, 1, 14_008),
            (79_000_000, 2, 20_949),
            (115_100_000, 4, 35_944),
            (199_500_000, 8, 54_112),
            (131_900_000, 3, 46_434),
            (578_500_000, 12, 85_688),
            (463_712_901, 13, 54_616), // Current guest, deep_term (with eval_steps).
            (1_166_600_000, 1, 183_584),
        ],
    ];
    /// Runs over the limit, at 2^23.
    const OVER_THE_LIMIT: Runs = &[
        (11_175_100_000, 128, 2_175_092),
        (15_369_900_000, 12, 2_465_496),
    ];
    /// Leaves that compute with numerals of 1,000 to 100,000 bytes, at 2^23 and at 2^22.
    const LARGE_NUMERALS: [Runs; 2] = [
        &[
            (371_000_000, 4, 32_336),
            (1_889_400_000, 8, 49_193),
            (378_700_000, 5, 20_497),
            (1_042_500_000, 8, 22_818),
            (555_200_000, 1, 5_732),
        ],
        &[
            (371_000_000, 4, 48_688),
            (1_889_400_000, 8, 74_048),
            (378_700_000, 5, 22_288),
            (1_042_500_000, 8, 18_656),
            (555_200_000, 1, 14_000),
        ],
    ];
    /// Runs of the guest of `--checker both`, with the cycles its own native check predicts.
    const SECOND_GUEST: [Runs; 2] = [
        &[
            (8_400_000, 0, 1_378),
            (195_900_000, 2, 20_568),
            (263_800_000, 3, 28_896),
            (310_800_000, 6, 36_320),
            (500_200_000, 13, 66_004),
            (434_200_000, 6, 60_400),
            (972_800_000, 11, 120_144),
            (1_026_100_000, 20, 104_416),
        ],
        &[
            (8_400_000, 0, 1_378),
            (195_900_000, 2, 26_616),
            (263_800_000, 3, 38_176),
            (310_800_000, 6, 49_044),
            (500_200_000, 13, 75_016),
            (434_200_000, 6, 82_620),
            (972_900_000, 11, 142_820),
            (1_026_200_000, 20, 113_204),
        ],
    ];

    #[test]
    fn the_measured_runs_are_inside_the_band() {
        let band = |run: &(u64, u64, u64), chunk_log2| {
            NANODA_GUEST.estimate(run.0, run.1 << 20, chunk_log2)
        };
        for (i, chunk_log2) in [23, 22].into_iter().enumerate() {
            for run in MEASURED[i] {
                let band = band(run, chunk_log2);
                assert!(
                    band.low <= run.2 && run.2 <= band.high,
                    "2^{chunk_log2}: {run:?} is not in {band:?}"
                );
            }
            // The high end holds these too. The low end does not hold the numerals, and for the
            // second guest it decides nothing.
            for run in LARGE_NUMERALS[i].iter().chain(SECOND_GUEST[i]) {
                let band = band(run, chunk_log2);
                assert!(run.2 <= band.high, "2^{chunk_log2}: {run:?}, {band:?}");
            }
            let under = |run: &(u64, u64, u64)| run.2 < band(run, chunk_log2).low;
            assert!(LARGE_NUMERALS[i].iter().any(under));
        }
        // Runs over the limit are in the band as well, and the estimate alone passes none.
        for run in OVER_THE_LIMIT {
            let band = band(run, 23);
            assert!(run.2 > LIMIT && band.low <= run.2 && run.2 <= band.high);
            assert_ne!(band.outlook(LIMIT), Outlook::Fits);
        }
    }

    #[test]
    fn the_outlook_compares_both_ends_with_the_limit() {
        let outlook = |low, high| Estimate { low, high }.outlook(1000);
        assert_eq!(outlook(10, 999), Outlook::Fits);
        assert_eq!(outlook(10, 1000), Outlook::Fits);
        assert_eq!(outlook(10, 1001), Outlook::Unsure);
        assert_eq!(outlook(1000, 5000), Outlook::Unsure);
        assert_eq!(outlook(1001, 5000), Outlook::Over);
    }

    #[test]
    fn shares_of_the_limit_read_as_percentages() {
        assert_eq!(percent(786, LIMIT), "0.04%");
        assert_eq!(percent(25_824, LIMIT), "1.2%");
        assert_eq!(percent(387_302, LIMIT), "18.7%");
        assert_eq!(percent(LIMIT, LIMIT), "100%");
        assert_eq!(percent(2_450_000, LIMIT), "118%");
        let band = Estimate {
            low: 1_000_000,
            high: 2_600_000,
        };
        assert_eq!(band.of_limit(LIMIT), "48.2% to 125%");
    }

    /// The whole check of a small export with an empty public environment, as guest input.
    fn small_guest_input() -> Vec<Vec<u8>> {
        use crate::stmt::{build_witness, guest_input_elements, GuestRequest, PublicEnvTree};
        let export = std::fs::read(
            std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("../guest/statement/tests/upstream/staged_containers.ndjson"),
        )
        .unwrap();
        let tree = PublicEnvTree::new(Vec::new()).unwrap();
        let witness = build_witness(&tree, &export).unwrap();
        let request = GuestRequest {
            target: "Staged.c".into(),
            axiom_whitelist: vec![],
            public_env_root: tree.root(),
        };
        guest_input_elements(&[7; 32], &request, &export, &witness)
            .unwrap()
            .to_vec()
    }

    /// The counted run against the SDK's `execute_chunked`, at a chunk size small enough for
    /// several chunks: the same committed bytes, cycles and chunk ends, and a share for every
    /// record.
    #[test]
    #[cfg_attr(
        not(pico_lean_embedded_elf),
        ignore = "needs the guest ELFs (guest/elf), which this build does not embed"
    )]
    fn chunks_as_the_sdk_does() {
        let elf = crate::checker::Checker::Nanoda.load_elf(None).unwrap();
        let input = small_guest_input();
        for chunk_size in [1 << 18, 1 << 23] {
            let mut stdin = pico_prover::Stdin::new();
            for element in &input {
                stdin.write_bytes(element);
            }
            let sdk = pico_prover::Prover::builder(&elf)
                .shipped_whitelist()
                .chunk_size(chunk_size)
                .execute_chunked(stdin)
                .unwrap();
            let counters = NonZeroUsize::new(2).unwrap();
            let counted = execute(&elf, &input, chunk_size, counters, None).unwrap();
            assert!(counted.complete);
            assert_eq!(counted.committed_bytes, sdk.committed_bytes);
            assert_eq!((counted.cycles, counted.chunks), (sdk.cycles, sdk.chunks));
            assert!(sdk.chunks > 1 || chunk_size == 1 << 23, "{}", sdk.chunks);
            // A chunk's share is at least that of the ladder's smallest row.
            let rows = counted.rows.unwrap();
            assert!(rows >= 132 * u64::from(sdk.chunks), "{rows}");
        }
    }

    /// A run that is over the limit it is given is not emulated to its end: the count stops
    /// once it has passed the limit, with what was counted until then. A run within its limit,
    /// to the unit, is counted whole.
    #[test]
    #[cfg_attr(
        not(pico_lean_embedded_elf),
        ignore = "needs the guest ELFs (guest/elf), which this build does not embed"
    )]
    fn the_count_stops_once_it_has_passed_its_limit() {
        let elf = crate::checker::Checker::Nanoda.load_elf(None).unwrap();
        let input = small_guest_input();
        let run = |stop_over| execute(&elf, &input, 1 << 18, NonZeroUsize::MIN, stop_over).unwrap();
        let whole = run(None);
        let rows = whole.rows.clone().unwrap();
        assert!(whole.complete && whole.chunks > 1, "{}", whole.chunks);
        // At a limit equal to its count the run is not over: counted to its end, as without.
        let at = run(Some(rows));
        assert!(at.complete);
        assert_eq!(at.rows, Ok(rows));
        assert_eq!(
            (at.cycles, at.chunks, &at.committed_bytes),
            (whole.cycles, whole.chunks, &whole.committed_bytes)
        );
        // Over a limit of nothing it is stopped after its first records.
        let stopped = run(Some(0));
        assert!(!stopped.complete);
        let counted = stopped.rows.unwrap();
        assert!(0 < counted && counted < rows, "{counted} of {rows}");
        assert!(stopped.chunks < whole.chunks, "{}", stopped.chunks);
        assert!(stopped.committed_bytes.is_empty() && stopped.cycles == 0);
    }

    #[test]
    fn plan_emulations_scales_across_cores_and_memory() {
        // Unknown memory (0 GiB) runs 1 leaf at a time and caps replay workers to 2.
        let unknown = plan_emulations_for(62, 62, 0, 32);
        assert_eq!(unknown.at_once.get(), 1);
        assert_eq!(unknown.workers.get(), 2);

        // Single-core host never oversubscribes.
        let one = plan_emulations_for(1, 1, 128, 32);
        assert_eq!(
            (one.at_once.get(), one.workers.get(), one.counters.get()),
            (1, 1, 1)
        );

        // 8 GiB host steps down from 2 workers (9 GiB) to 1 worker (8 GiB) so budget fits RAM.
        let ram8 = plan_emulations_for(16, 16, 8, 32);
        assert_eq!(
            (ram8.at_once.get(), ram8.workers.get(), ram8.counters.get()),
            (1, 1, 1)
        );

        // 32 GiB host runs 2 leaves at a time with 4 replay workers each (2 * 11 GiB <= 32 GiB).
        let ram32 = plan_emulations_for(32, 32, 32, 32);
        assert_eq!(
            (
                ram32.at_once.get(),
                ram32.workers.get(),
                ram32.counters.get()
            ),
            (2, 4, 2)
        );
        assert!((ram32.at_once.get() as u64) * emulation_gib(ram32.workers.get()) <= 32);

        // 64 GiB host with 32 threads runs 5 leaves at a time (5 * 11 GiB <= 64 GiB).
        let ram64 = plan_emulations_for(32, 32, 64, 32);
        assert_eq!(
            (
                ram64.at_once.get(),
                ram64.workers.get(),
                ram64.counters.get()
            ),
            (5, 4, 2)
        );

        // Large multi-core hosts divide threads across ~5-thread leaf teams (1 snapshot + 4 replay
        // workers; microsecond counter-based shaping needs at most 2 sleeping counter threads)
        // when many leaves are pending, and cap per-leaf workers at 4 when 1 leaf is pending.
        let many_62 = plan_emulations_for(62, 62, 920, 25);
        assert_eq!(
            (
                many_62.at_once.get(),
                many_62.workers.get(),
                many_62.counters.get()
            ),
            (12, 4, 2)
        );

        let many_124 = plan_emulations_for(124, 124, 920, 25);
        assert_eq!(
            (
                many_124.at_once.get(),
                many_124.workers.get(),
                many_124.counters.get()
            ),
            (25, 4, 2)
        );

        let single_62 = plan_emulations_for(62, 62, 920, 1);
        assert_eq!(
            (
                single_62.at_once.get(),
                single_62.workers.get(),
                single_62.counters.get()
            ),
            (1, 4, 2)
        );
    }

    /// Snapshot-pipeline row counting (`execute_with_workers`) and zero-clone counter-derived
    /// record shaping produce the exact same per-record shape, share, cycles, chunk count,
    /// committed bytes and global row count as `emulate_with_opts_streaming` +
    /// `riscv::shape_record` (including the `verify_fast_shape` cross-check path).
    #[test]
    #[cfg_attr(
        not(pico_lean_embedded_elf),
        ignore = "needs the guest ELFs (guest/elf), which this build does not embed"
    )]
    fn pipeline_matches_serial_interpreter_counts() {
        let elf = crate::checker::Checker::Nanoda.load_elf(None).unwrap();
        let input = small_guest_input();
        let chips = RiscvChipType::<Kb>::all_chips();
        let params = params();
        for chunk_size in [1 << 18, 1 << 23] {
            let program = Compiler::new(SourceType::RISCV, &elf).unwrap().compile();
            let mut stdin = EmulatorStdin::new_builder::<KoalaBearPoseidon2>();
            for element in &input {
                stdin.write_slice(element);
            }
            let stdin = stdin.finalize();
            let mut serial_rows = 0u64;
            let serial = riscv::emulate_with_opts_streaming(
                program,
                &stdin,
                emulator_opts(chunk_size),
                |mut record| {
                    assert!(
                        fast_natural_heights(&record).is_some(),
                        "fast_natural_heights missed record (cpu={})",
                        record.is_cpu_chunk
                    );
                    let fast = share(&chips, &params, record.clone(), false).unwrap();
                    let checked = share(&chips, &params, record.clone(), true).unwrap();
                    assert_eq!(fast, checked, "chunk_size={chunk_size}");
                    riscv::shape_record(&chips, &mut record);
                    let shape = record.shape.as_ref().expect("shape_record sets the shape");
                    let slow = share_of_shape(&params, |chip| shape.inner.get(chip).copied());
                    assert_eq!(fast, slow, "chunk_size={chunk_size}");
                    serial_rows += slow;
                },
            )
            .unwrap();

            let piped = execute_with_workers(
                &elf,
                &input,
                chunk_size,
                NonZeroUsize::new(4).unwrap(),
                NonZeroUsize::new(2).unwrap(),
                None,
            )
            .unwrap();
            assert!(piped.complete);
            assert_eq!(piped.committed_bytes, serial.committed_bytes);
            assert_eq!((piped.cycles, piped.chunks), (serial.cycles, serial.chunks));
            assert_eq!(piped.rows.unwrap(), serial_rows);
        }
    }
}
