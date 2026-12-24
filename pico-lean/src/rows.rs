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
    num::NonZeroUsize,
    panic::AssertUnwindSafe,
    sync::{
        atomic::{AtomicU64, Ordering},
        mpsc, Mutex,
    },
};

use pico_mle_core::config::{riscv_params_with_128_bits_security, SystemParams};
use pico_prover::ProveError;
use pico_vm::{
    compiler::riscv::compiler::{Compiler, SourceType},
    configs::stark_config::KoalaBearPoseidon2,
    emulator::{
        opts::{EmulatorOpts, ReplayWorkers, SnapshotMainMode},
        riscv::{
            chunk_split::{event_limit_scale, event_limits_off},
            emulator::EmulationError,
            record::EmulationRecord,
            syscalls::SyscallCode,
        },
        stdin::EmulatorStdin,
    },
    instances::chiptype::riscv_chiptype::RiscvChipType,
    machine::chip::MetaChip,
    mle::machine::{
        global_logup,
        riscv::{self, air_name, EmulateError, Kb},
        shape::MLE_MIN_LOG_HEIGHT,
    },
    primitives::consts::MAX_LOG_NUMBER_OF_CHUNKS,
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
    /// highest over the measured runs, each moved a tenth outwards.
    pub per_million_cycles: (f64, f64),
    /// The same at chunks of 2^22 instructions, which end sooner and take other shapes.
    pub per_million_cycles_small_chunks: (f64, f64),
    /// What the high end allows on top for a run of a few chunks: a last chunk that is nearly
    /// empty still takes a whole shape's share, and so do the memory and precompile records.
    pub fixed: u64,
}

/// The default guest and the leaf guest (nanoda), from the native check's figures and the exact
/// counts of their runs. At 2^23, 64 runs of 49M to 18.8G cycles took 97 to 269 units per
/// million predicted cycles. At 2^22, 16 runs of 49M to 1.0G cycles took 148 to 355. Only the
/// high end holds a run that computes with numerals of 1,000 bytes and more: its cycles are
/// predicted too high (`cutter::PREDICTION_SPREAD_PERCENT`), and such runs took as few as 10 and
/// 18 units. The guest of `--checker both` keeps to the same band by its own native check, which
/// makes the requests of both checkers: 13 runs of 95M to 0.9G cycles took 100 to 156 units at
/// 2^23 and 106 to 214 at 2^22.
pub const NANODA_GUEST: Model = Model {
    per_million_cycles: (87.0, 296.0),
    per_million_cycles_small_chunks: (133.0, 391.0),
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

/// Run the guest in the emulator as a whitelist-mode prover does, and add up its records' shares
/// of the global row count.
///
/// Pico's SDK hands back no records, so this drives the VM itself, on one interpreter: it makes
/// the records the prover's emulation makes, and it waits while `counters` threads shape the
/// records it has handed on, so the run never holds more than `counters` of them and the one
/// it waits to hand on. Shaping a record costs about as much as emulating it, which makes this
/// run several times slower than `execute_chunked`.
///
/// `stop_over`: a limit after which nothing more is wanted of the run. Once the records
/// counted so far add up to more, the emulation is stopped and the result is not `complete`.
/// The counters work behind the emulator, so the run goes a few records past the point.
pub fn execute(
    elf: &[u8],
    input: &[Vec<u8>],
    chunk_size: u32,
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

    let chips = RiscvChipType::<Kb>::all_chips();
    let params = riscv_params_with_128_bits_security(riscv::DEFAULT_LOG_STACKED_HEIGHT);
    let shares = Mutex::new(Vec::new());
    // What the counters have added up so far, for the emulator to stop on.
    let so_far = AtomicU64::new(0);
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
                    let counted = (index, record.is_cpu_chunk, share(&chips, &params, record));
                    if let Ok(share) = &counted.2 {
                        so_far.fetch_add(*share, Ordering::Relaxed);
                    }
                    shares.lock().unwrap().push(counted);
                })
                .expect("a row counter could not be started");
        }
        let mut index = 0;
        let run = std::panic::catch_unwind(AssertUnwindSafe(|| {
            riscv::emulate_with_opts_streaming(
                program,
                &stdin,
                emulator_opts(chunk_size),
                |record| {
                    if stop_over.is_some_and(|limit| so_far.load(Ordering::Relaxed) > limit) {
                        // Not a panic: no hook runs, and `catch_unwind` below takes it.
                        std::panic::resume_unwind(Box::new(PassedTheLimit));
                    }
                    index += 1;
                    // A counter that panicked is gone; the others still take records.
                    let _ = records.send((index, record));
                },
            )
        }));
        drop(records);
        run
    });
    // `None`: the run was stopped over its limit, and did not end.
    let run = match run {
        Err(payload) if payload.is::<PassedTheLimit>() => None,
        run => Some(
            run.map_err(|payload| ProveError::EmulationAborted(panic_message(&*payload)))?
                .map_err(|e| match e {
                    EmulateError::Emulation(EmulationError::UnsupportedSyscall(code)) => {
                        ProveError::UnsupportedSyscall {
                            code,
                            name: SyscallCode::try_from_u32(code)
                                .map_or_else(|| "unrecognised".to_string(), |c| format!("{c:?}")),
                        }
                    }
                    e => ProveError::Emulate(e),
                })?,
        ),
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

/// A record's share of the global row count: the whitelist shape the prover pins it to
/// (`shape_record`, which the GPU pipeline calls on every record), then Pico's count over that
/// shape's heights. Pico panics on a record no provable shape holds; the panic's message is the
/// error.
fn share(
    chips: &[MetaChip<Kb, RiscvChipType<Kb>>],
    params: &SystemParams,
    mut record: EmulationRecord,
) -> Result<u64, String> {
    std::panic::catch_unwind(AssertUnwindSafe(|| {
        riscv::shape_record(chips, &mut record);
        let shape = record.shape.as_ref().expect("shape_record sets the shape");
        share_of_shape(params, |chip| shape.inner.get(chip).copied())
    }))
    .map_err(|payload| panic_message(&*payload))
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
            (1_166_600_000, 1, 130_848),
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
}
