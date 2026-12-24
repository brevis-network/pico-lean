//! Native fast-fail before proving: the check of the chosen guest (`Checker::check`), the same code
//! the guest runs, over the exact guest input. Nobody trusts its result; it only saves a long proof the
//! guest would reject.
//!
//! nanoda panics on ill-typed input and exits the process on some records (unsafe/partial
//! definitions), so the check runs in a child process: `pico-lean __precheck`.

use std::{
    io::Read,
    path::Path,
    process::{Command, ExitStatus, Stdio},
    sync::mpsc::{self, RecvTimeoutError},
    time::Duration,
};

use anyhow::{bail, ensure, Context, Result};

use crate::{
    checker::Checker,
    heapsim,
    stmt::{self, PublicStatement},
};

/// Precheck estimate together with per-private-unit allocation costs (in topological export order)
/// when running a single-export `nanoda` precheck.
#[derive(Clone, Debug)]
pub struct ProfiledEstimate {
    pub estimate: Estimate,
    pub private_unit_bytes: Vec<u64>,
}

fn parse_unit_bytes(line: &str) -> Option<Vec<u64>> {
    let rest = line.strip_prefix("unit_bytes=")?;
    if rest.is_empty() {
        return Some(Vec::new());
    }
    rest.split(',').map(|s| s.parse::<u64>().ok()).collect()
}

/// What the precheck child measured, from which the guest's cost is estimated.
#[derive(Clone, Copy, Debug)]
pub struct Estimate {
    /// Guest heap the check takes, under a model of the guest's allocator.
    pub heap_peak: u64,
    /// Bytes requested during the check.
    pub bytes: u64,
}

impl Estimate {
    fn parse(line: &str) -> Option<Self> {
        let mut e = Estimate {
            heap_peak: 0,
            bytes: 0,
        };
        for kv in line.split_whitespace() {
            let (k, v) = kv.split_once('=')?;
            let v: u64 = v.parse().ok()?;
            match k {
                "heap_peak" => e.heap_peak = v,
                "bytes" => e.bytes = v,
                _ => {}
            }
        }
        Some(e)
    }
}

fn gib(bytes: u64) -> f64 {
    bytes as f64 / (1u64 << 30) as f64
}

/// The guest heap a native check may take, in bytes; 0 for no limit.
#[derive(Clone, Copy, Debug, Default)]
pub struct HeapLimits {
    /// The whole check: for input that one guest will run.
    pub whole: u64,
    /// The check of any one declaration: for a proof that can still be cut into segments, since no
    /// cut makes a declaration smaller.
    pub declaration: u64,
}

/// What a native check that ran to an end came to.
#[derive(Debug)]
pub enum Outcome {
    Passed(ProfiledEstimate),
    /// It went past one of its [`HeapLimits`].
    OutOfHeap,
    /// The checker refused the input.
    Rejected(ExitStatus),
}

impl Outcome {
    /// The estimate, or the error `prove` ends with.
    pub fn passed(self, limits: HeapLimits, log: &Path) -> Result<ProfiledEstimate> {
        match self {
            Outcome::Passed(estimate) => Ok(estimate),
            Outcome::OutOfHeap if limits.whole == 0 => bail!(
                "the guest would run out of heap: checking one declaration of this proof natively \
                 takes more than the guest's {:.2} GiB under the guest's allocator, so cutting the \
                 proof into segments cannot help. Nothing was proved; pass --ignore-heap-estimate \
                 to run the guest anyway",
                gib(limits.declaration)
            ),
            Outcome::OutOfHeap => bail!(
                "the guest would run out of heap: checking this proof natively takes more than the \
                 guest's {:.2} GiB under the guest's allocator. Nothing was proved; pass \
                 --ignore-heap-estimate to run the guest anyway",
                gib(limits.whole)
            ),
            Outcome::Rejected(status) => bail!(
                "native precheck rejected the proof ({}); details in {}. Nothing was proved: the \
                 in-guest checker would reject it too",
                status,
                log.display()
            ),
        }
    }
}

/// `test-faults` builds only: when set, the child copies its input to stderr, then never returns.
#[cfg(feature = "test-faults")]
pub const HANG_VAR: &str = "PICO_LEAN_PRECHECK_HANG";

/// The guest input as the files `prove` wrote: what the child reads.
#[derive(Clone, Copy)]
pub struct Input<'a> {
    pub export: &'a Path,
    pub request: &'a Path,
    pub witness: &'a Path,
}

/// Run [`check_in_process`] in a child and require it to produce `expected` within `limit`; past
/// that the child is killed. The child's stderr (which can name private declarations) goes to
/// `log` only.
pub fn run(
    input: Input<'_>,
    expected: &PublicStatement,
    heap_limit: u64,
    checker: Checker,
    log: &Path,
    limit: Duration,
) -> Result<Estimate> {
    let limits = HeapLimits {
        whole: heap_limit,
        declaration: 0,
    };
    let outcome = run_bytes(input, &expected.encode(), limits, checker, log, limit)?;
    Ok(outcome.passed(limits, log)?.estimate)
}

/// Run [`check_in_process`] in a child and require its committed bytes to equal
/// `expected_committed`. Works for both single-proof [`PublicStatement`] and chained
/// [`stmt::SegmentStatement`] runs, and returns per-private-unit allocation bytes when profiled.
/// A refusal is an [`Outcome`]; an error is a check that came to no end, or passed something else.
pub fn run_bytes(
    input: Input<'_>,
    expected_committed: &[u8],
    heap: HeapLimits,
    checker: Checker,
    log: &Path,
    limit: Duration,
) -> Result<Outcome> {
    let exe = std::env::current_exe()?;
    let mut child = Command::new(exe);
    child
        .arg("__precheck")
        .args([input.export, input.request, input.witness])
        .arg(heap.whole.to_string())
        .arg(checker.name())
        .args(["--declaration-heap", &heap.declaration.to_string()])
        .stdin(Stdio::null())
        .stderr(std::fs::File::create(log)?);
    // A killed child has no exit code, so a timeout never reads as the heap exit below.
    let Some((status, stdout)) =
        output_within(&mut child, limit).context("cannot run the precheck")?
    else {
        bail!(
            "native precheck timed out after {} s and was stopped; details in {} (private). \
             Nothing was proved. If the proof needs longer, raise --precheck-timeout <SECONDS>",
            limit.as_secs(),
            log.display()
        );
    };
    if status.code() == Some(heapsim::EXIT_OUT_OF_HEAP) {
        return Ok(Outcome::OutOfHeap);
    }
    if !status.success() {
        return Ok(Outcome::Rejected(status));
    }
    let stdout = String::from_utf8_lossy(&stdout);
    let mut lines = stdout.lines();
    let committed =
        hex::decode(lines.next().unwrap_or("").trim()).context("precheck printed no statement")?;
    let estimate = lines
        .next()
        .and_then(Estimate::parse)
        .context("precheck printed no estimate")?;
    let private_unit_bytes = lines.next().and_then(parse_unit_bytes).unwrap_or_default();
    ensure!(
        committed == expected_committed,
        "native precheck accepted the proof, but for a different statement than the challenge's \
         (details in {}): the theorem's statement, the axiom whitelist or the public environment \
         does not match",
        log.display()
    );
    Ok(Outcome::Passed(ProfiledEstimate {
        estimate,
        private_unit_bytes,
    }))
}

/// Run [`unfolded_in_process`] in a child on the input of the uncut proof, for the private units of
/// a segment the checker refused. Returns `(unit, first)` pairs: the segment that holds `unit` must
/// start at private unit `first` or before (see `stmt::find_unfolded_private_theorems`).
///
/// A child that is stopped (time, heap) has not looked at every unit. The segment is then kept with
/// everything before it, which is how the uncut proof passed.
pub fn unfolded_theorems(
    whole: Input<'_>,
    units: (usize, usize),
    declaration_heap: u64,
    log: &Path,
    limit: Duration,
) -> Result<Vec<(usize, usize)>> {
    let mut child = Command::new(std::env::current_exe()?);
    child
        .arg("__unfolded")
        .args([whole.export, whole.request, whole.witness])
        .args([units.0.to_string(), units.1.to_string()])
        .arg(declaration_heap.to_string())
        .stdin(Stdio::null())
        .stderr(std::fs::File::create(log)?);
    let ended = output_within(&mut child, limit).context("cannot run the precheck")?;
    let (mut found, mut complete) = (Vec::new(), false);
    if let Some((status, stdout)) = ended {
        complete = status.success();
        for line in String::from_utf8_lossy(&stdout).lines() {
            let pair = line.split_once(' ').and_then(|(unit, first)| {
                Some((unit.parse::<usize>().ok()?, first.parse::<usize>().ok()?))
            });
            match pair {
                Some((unit, first)) if first < units.0 && (units.0..units.1).contains(&unit) => {
                    found.push((unit, first));
                }
                _ => bail!("unexpected output from the precheck; see {}", log.display()),
            }
        }
    }
    if !complete {
        found.push((units.1 - 1, 0));
    }
    Ok(found)
}

/// The command's exit status and stdout, or `None` if it was still running at `limit` and was
/// killed. The end of its stdout is what signals the exit.
fn output_within(
    cmd: &mut Command,
    limit: Duration,
) -> std::io::Result<Option<(ExitStatus, Vec<u8>)>> {
    let mut child = cmd.stdout(Stdio::piped()).spawn()?;
    let mut pipe = child.stdout.take().expect("stdout is piped");
    let (tx, rx) = mpsc::channel();
    std::thread::spawn(move || {
        let mut out = Vec::new();
        let read = pipe.read_to_end(&mut out).map(|_| out);
        tx.send(read).ok();
    });
    let read = rx.recv_timeout(limit);
    if read.is_err() {
        child.kill()?;
    }
    let status = child.wait()?;
    match read {
        Ok(out) => Ok(Some((status, out?))),
        Err(RecvTimeoutError::Timeout) => Ok(None),
        Err(RecvTimeoutError::Disconnected) => unreachable!("the reader always sends"),
    }
}

/// The child: check, then print the statement the guest would commit, as hex.
pub fn check_in_process(
    export: &Path,
    request: &Path,
    witness: &Path,
    heap: HeapLimits,
    checker: Checker,
) -> Result<()> {
    // Before the heap model starts, so a large input cannot end the child with the heap exit.
    #[cfg(feature = "test-faults")]
    if std::env::var_os(HANG_VAR).is_some() {
        eprintln!("{}", String::from_utf8_lossy(&std::fs::read(export)?));
        loop {
            std::thread::park();
        }
    }
    heapsim::start(heap.whole, heap.declaration);
    let (committed, unit_costs) = match checker {
        Checker::Nanoda => {
            let (ef, format) = {
                let export = std::fs::read(export)?;
                stmt::parse_export_binary(&export)?
            };
            let request = {
                let raw = std::fs::read(request)?;
                stmt::decode_any_request(&raw)?
            };
            let witness_raw = std::fs::read(witness)?;
            let (out, costs) = stmt::check_any_parsed_export_raw_witness_profiled(
                &request,
                ef,
                &format,
                witness_raw,
                Some(&heapsim::mark_unit),
            )?;
            (out.encode(), costs)
        }
        Checker::Both => {
            let export = std::fs::read(export)?;
            let request = stmt::decode_request(&std::fs::read(request)?)?;
            let witness = stmt::decode_witness(&std::fs::read(witness)?)?;
            let statement = checker.check(&request, &export, &witness)?;
            (statement.encode(), Vec::new())
        }
    };
    eprintln!("precheck passed");
    // Stop the model before the output below allocates.
    let stats = heapsim::stop();
    println!("{}", hex::encode(committed));
    println!("heap_peak={} bytes={}", stats.heap_peak, stats.bytes);
    if !unit_costs.is_empty() {
        let joined = unit_costs
            .iter()
            .map(|c| c.to_string())
            .collect::<Vec<_>>()
            .join(",");
        println!("unit_bytes={joined}");
    }
    Ok(())
}

/// The child of [`unfolded_theorems`]: prints each pair as soon as it is known. The model runs only
/// to stop a unit that would take more heap than any guest has.
pub fn unfolded_in_process(
    export: &Path,
    request: &Path,
    witness: &Path,
    units: std::ops::Range<usize>,
    declaration_heap: u64,
) -> Result<()> {
    let request = stmt::decode_request(&std::fs::read(request)?)?;
    let (export, witness) = (std::fs::read(export)?, std::fs::read(witness)?);
    heapsim::start(0, declaration_heap);
    stmt::find_unfolded_private_theorems(
        &request,
        &export,
        &witness,
        units,
        || {
            heapsim::mark_unit();
        },
        |unit, first| println!("{unit} {first}"),
    )?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use std::time::Instant;

    use super::*;

    fn sh(script: &str) -> Command {
        let mut c = Command::new("sh");
        c.args(["-c", script]);
        c
    }

    #[test]
    fn a_child_that_ends_in_time_keeps_its_status_and_output() {
        let limit = Duration::from_secs(60);
        let (status, out) = output_within(&mut sh("echo hi; exit 3"), limit)
            .unwrap()
            .unwrap();
        assert_eq!((status.code(), out.as_slice()), (Some(3), &b"hi\n"[..]));
    }

    #[test]
    fn a_child_that_never_ends_is_stopped_at_the_limit() {
        let start = Instant::now();
        let out = output_within(&mut sh("exec sleep 600"), Duration::from_secs(1)).unwrap();
        assert!(out.is_none());
        assert!(start.elapsed() < Duration::from_secs(6));
    }
}
