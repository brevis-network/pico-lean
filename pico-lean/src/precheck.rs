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

/// `test-faults` builds only: when set, the child copies its input to stderr, then never returns.
#[cfg(feature = "test-faults")]
pub const HANG_VAR: &str = "PICO_LEAN_PRECHECK_HANG";

/// The guest input as the files `prove` wrote: what the child reads.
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
    let exe = std::env::current_exe()?;
    let mut child = Command::new(exe);
    child
        .arg("__precheck")
        .args([input.export, input.request, input.witness])
        .arg(heap_limit.to_string())
        .arg(checker.name())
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
        bail!(
            "the guest would run out of heap: checking this proof natively takes more than the \
             guest's {:.2} GiB under the guest's allocator. Nothing was proved; pass \
             --ignore-heap-estimate to run the guest anyway",
            gib(heap_limit)
        );
    }
    if !status.success() {
        bail!(
            "native precheck rejected the proof ({}); details in {}. Nothing was proved: the \
             in-guest checker would reject it too",
            status,
            log.display()
        );
    }
    let stdout = String::from_utf8_lossy(&stdout);
    let mut lines = stdout.lines();
    let committed =
        hex::decode(lines.next().unwrap_or("").trim()).context("precheck printed no statement")?;
    let estimate = lines
        .next()
        .and_then(Estimate::parse)
        .context("precheck printed no estimate")?;
    ensure!(
        committed == expected.encode(),
        "native precheck accepted the proof, but for a different statement than the challenge's \
         (details in {}): the theorem's statement, the axiom whitelist or the public environment \
         does not match",
        log.display()
    );
    Ok(estimate)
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
    heap_limit: u64,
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
    heapsim::start(heap_limit);
    let export = std::fs::read(export)?;
    let request = stmt::decode_request(&std::fs::read(request)?)?;
    let witness = stmt::decode_witness(&std::fs::read(witness)?)?;
    let statement = checker.check(&request, &export, &witness)?;
    eprintln!("precheck passed");
    // Stop the model before the output below allocates.
    let stats = heapsim::stop();
    println!("{}", hex::encode(statement.encode()));
    println!("heap_peak={} bytes={}", stats.heap_peak, stats.bytes);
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
