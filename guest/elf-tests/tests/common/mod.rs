//! Shared by the emulated tests: the three compiled ELFs, and a split run through them.
#![allow(dead_code)]

use std::{
    collections::HashMap,
    io::Write,
    ops::Range,
    sync::{
        atomic::{AtomicUsize, Ordering},
        Arc, Mutex, OnceLock,
    },
};

use pico_lean_elf_tests::{
    compile, emulate, fold_claims,
    host::{aggregate_native, salt_of, Case},
    program_id, sha256, Guest, Refused, Run,
};
use pico_lean_statement::{Claim, LeafChecked};
use pico_vm::compiler::riscv::program::Program;

pub struct Elfs {
    pub single: Arc<Program>,
    pub leaf: Arc<Program>,
    pub agg: Arc<Program>,
    /// The program id of the committed leaf ELF.
    pub leaf_id: [u32; 8],
}

pub fn elfs() -> &'static Elfs {
    static ELFS: OnceLock<Elfs> = OnceLock::new();
    ELFS.get_or_init(|| Elfs {
        single: compile(&Guest::Single.elf()),
        leaf: compile(&Guest::Leaf.elf()),
        agg: compile(&Guest::Agg.elf()),
        leaf_id: program_id(&Guest::Leaf.elf()),
    })
}

/// Every way of cutting `units` units into leaves: every subset of the boundaries between two
/// units, the empty one (a single leaf) included.
pub fn every_cut(units: usize) -> Vec<Vec<usize>> {
    assert!((1..=20).contains(&units));
    (0u32..1 << (units - 1))
        .map(|mask| (1..units).filter(|b| mask >> (b - 1) & 1 == 1).collect())
        .collect()
}

/// Every range of units a leaf of some cut can have.
pub fn every_range(units: usize) -> Vec<Range<usize>> {
    (0..units)
        .flat_map(|start| (start + 1..=units).map(move |end| start..end))
        .collect()
}

/// Run `job` on every item, on a few threads.
pub fn in_parallel<T: Sync, R: Send>(items: &[T], job: impl Fn(&T) -> R + Sync) -> Vec<R> {
    let threads = std::thread::available_parallelism()
        .map_or(4, |n| n.get())
        .min(16);
    let next = AtomicUsize::new(0);
    let results: Mutex<Vec<(usize, R)>> = Mutex::new(Vec::new());
    std::thread::scope(|scope| {
        for _ in 0..threads.min(items.len()) {
            scope.spawn(|| loop {
                let i = next.fetch_add(1, Ordering::Relaxed);
                let Some(item) = items.get(i) else { break };
                let result = job(item);
                results.lock().unwrap().push((i, result));
            });
        }
    });
    let mut results = results.into_inner().unwrap();
    results.sort_by_key(|(i, _)| *i);
    results.into_iter().map(|(_, r)| r).collect()
}

/// One leaf through the native check and through the leaf ELF. The two must agree: both
/// accept, with the same committed bytes and no claim made, or both refuse.
pub fn leaf_both_ways(case: &Case, units: &Range<usize>) -> Option<(LeafChecked, Run)> {
    let leaf = case.leaf(units);
    let salt = salt_of(units);
    let native = case.leaf_native(&leaf, &salt);
    let run = emulate(&elfs().leaf, &case.leaf_input(&leaf, &salt));
    match (native, run) {
        (Ok(native), Ok(run)) => {
            assert_eq!(
                run.committed,
                native.record.encode(),
                "units {units:?}: the leaf ELF's record is not the native one"
            );
            assert_eq!(run.deferred_digest, [0; 8], "a leaf claims nothing");
            Some((native, run))
        }
        (Err(_), Err(_)) => None,
        (native, run) => panic!(
            "units {units:?}: native {:?}, the leaf ELF {:?}",
            native.map(|c| c.record),
            run.map(|r| r.cycles)
        ),
    }
}

/// The leaves of a case, by the range of units each establishes: `None` where the native check
/// and the leaf ELF both refuse.
pub type Leaves = HashMap<Range<usize>, Option<(LeafChecked, Run)>>;

/// Every leaf in `ranges` through the native check and the leaf ELF.
pub fn leaves_both_ways(case: &Case, ranges: &[Range<usize>]) -> Leaves {
    ranges
        .iter()
        .cloned()
        .zip(in_parallel(ranges, |units| leaf_both_ways(case, units)))
        .collect()
}

/// The single-run guest on `case`: the native check and the ELF agree, and the run is returned.
pub fn single_both_ways(case: &Case) -> Run {
    let want = case.single_native().expect("the single-run check accepts");
    let run = emulate(&elfs().single, &case.single_input()).expect("the single-run ELF accepts");
    assert_eq!(
        run.committed,
        want.encode(),
        "single-run ELF against native"
    );
    assert_eq!(
        run.deferred_digest, [0; 8],
        "the single-run guest claims nothing"
    );
    run
}

/// The leaves of `cut`, if each was accepted.
fn parts<'a>(
    case: &Case,
    leaves: &'a Leaves,
    cut: &[usize],
) -> Option<Vec<&'a (LeafChecked, Run)>> {
    case.ranges(cut)
        .iter()
        .map(|units| leaves[units].as_ref())
        .collect()
}

/// `cut` through the native `aggregate`: the statement must be `expected`, the single run's
/// under the split checker's identity. `false` if a leaf of the cut was refused.
pub fn cut_natively(case: &Case, leaves: &Leaves, cut: &[usize], expected: &[u8]) -> bool {
    let Some(parts) = parts(case, leaves, cut) else {
        return false;
    };
    let checked: Vec<LeafChecked> = parts.iter().map(|(c, _)| c.clone()).collect();
    let native = aggregate_native(elfs().leaf_id, &case.agg_request(&checked))
        .unwrap_or_else(|e| panic!("cut {cut:?}: native aggregate: {e}"));
    assert_eq!(
        native.statement.encode(),
        expected,
        "cut {cut:?}: native aggregate"
    );
    true
}

/// `cut` through the aggregator ELF, against the native `aggregate`, the statement `expected`
/// (the single run's under the split checker's identity) and the leaf ELF's own runs. Returns a
/// line of counts and cycles, or `None` if a leaf of the cut was refused.
pub fn cut_through_the_aggregator(
    case: &Case,
    leaves: &Leaves,
    cut: &[usize],
    expected: &[u8],
) -> Option<String> {
    let elfs = elfs();
    let parts = parts(case, leaves, cut)?;
    let checked: Vec<LeafChecked> = parts.iter().map(|(c, _)| c.clone()).collect();
    let request = case.agg_request(&checked);
    let native = aggregate_native(elfs.leaf_id, &request)
        .unwrap_or_else(|e| panic!("cut {cut:?}: native aggregate: {e}"));
    let run = emulate(&elfs.agg, &[request.encode()])
        .unwrap_or_else(|e| panic!("cut {cut:?}: the aggregator ELF: {e:?}"));

    assert_eq!(
        run.committed,
        native.statement.encode(),
        "cut {cut:?}: ELF against native"
    );
    assert_eq!(
        run.committed, expected,
        "cut {cut:?}: against the single run's statement under the split checker"
    );
    // What the aggregator ELF claimed, against the leaf ELF's own runs: the id of the committed
    // leaf ELF with the SHA-256 of what each run committed, in order.
    let claims: Vec<Claim> = parts
        .iter()
        .map(|(_, leaf_run)| Claim {
            leaf_id: elfs.leaf_id,
            record_digest: sha256(&leaf_run.committed),
        })
        .collect();
    assert_eq!(claims, native.claims, "cut {cut:?}");
    assert_eq!(
        run.deferred_digest,
        fold_claims(&claims),
        "cut {cut:?}: the aggregator ELF's chain of claims"
    );

    let work = request.work();
    let (assumed, established): (u64, u64) = work
        .leaves
        .iter()
        .fold((0, 0), |(a, e), l| (a + l.assumed, e + l.established));
    Some(format!(
        "{}\t{}\t{assumed}\t{established}\t{}\t{}\t{}\t{}\t{}",
        cut.iter()
            .map(|c| c.to_string())
            .collect::<Vec<_>>()
            .join(","),
        parts.len(),
        work.bytes_hashed(),
        work.request_bytes,
        run.cycles,
        run.chunks,
        parts.iter().map(|(_, r)| r.cycles).sum::<u64>(),
    ))
}

/// The cycles of the runs, as two tables in the test's scratch directory: `<name>-leaves.tsv`
/// (one line per accepted leaf) and `<name>-cuts.tsv` (one line per cut through the aggregator).
pub fn write_cycles(name: &str, single: Option<&Run>, leaves: &Leaves, cuts: &[String]) {
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR"));
    let mut file = std::fs::File::create(dir.join(format!("{name}-leaves.tsv"))).unwrap();
    match single {
        Some(single) => writeln!(
            file,
            "# single-run guest: {} cycles, {} chunk(s)",
            single.cycles, single.chunks
        ),
        None => writeln!(file, "# single-run guest: refused"),
    }
    .unwrap();
    writeln!(file, "start\tend\tassumed\testablished\tcycles\tchunks").unwrap();
    let mut ranges: Vec<&Range<usize>> = leaves.keys().collect();
    ranges.sort_by_key(|r| (r.start, r.end));
    for units in ranges {
        if let Some((checked, run)) = &leaves[units] {
            writeln!(
                file,
                "{}\t{}\t{}\t{}\t{}\t{}",
                units.start,
                units.end,
                checked.assumed.len(),
                checked.established.len(),
                run.cycles,
                run.chunks
            )
            .unwrap();
        }
    }
    let mut file = std::fs::File::create(dir.join(format!("{name}-cuts.tsv"))).unwrap();
    writeln!(
        file,
        "cuts\tleaves\tassumed\testablished\tbytes_hashed\trequest_bytes\tagg_cycles\tagg_chunks\tleaf_cycles_sum"
    )
    .unwrap();
    cuts.iter().for_each(|row| writeln!(file, "{row}").unwrap());
    eprintln!("{name}: cycles of every run in {}", dir.display());
}

/// The runs given to the tests through the environment: the directories of
/// `PICO_LEAN_SPLIT_OUT` and the cache directory of `PICO_LEAN_CACHE`. `None` when the first is
/// not set.
pub fn given_runs() -> Option<(Vec<std::path::PathBuf>, std::path::PathBuf)> {
    let outs = std::env::var_os("PICO_LEAN_SPLIT_OUT")?;
    let cache = std::env::var_os("PICO_LEAN_CACHE")
        .expect("PICO_LEAN_CACHE: the cache directory of the runs in PICO_LEAN_SPLIT_OUT");
    Some((std::env::split_paths(&outs).collect(), cache.into()))
}

/// A refusal by an ELF: the run ended with a non-zero exit code, so nothing it wrote counts
/// as committed.
pub fn refuses(run: Result<Run, Refused>, what: &str) -> Refused {
    match run {
        Ok(run) => panic!(
            "{what}: accepted, committed {} byte(s)",
            run.committed.len()
        ),
        Err(refused) => {
            assert!(
                refused.exit_code.is_some_and(|code| code != 0),
                "{what}: not a halt with a non-zero exit code: {refused:?}"
            );
            refused
        }
    }
}
