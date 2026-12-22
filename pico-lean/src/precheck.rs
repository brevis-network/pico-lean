//! Native fast-fail before proving: the statement crate's `check_export`, the same code the guest
//! runs, over the exact guest input. Nobody trusts its result; it only saves a long proof the
//! guest would reject.
//!
//! nanoda panics on ill-typed input and exits the process on some records (unsafe/partial
//! definitions), so the check runs in a child process: `pico-lean __precheck`.

use std::{
    path::Path,
    process::{Command, Stdio},
};

use anyhow::{bail, ensure, Context, Result};

use crate::{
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

pub fn gib(bytes: u64) -> f64 {
    bytes as f64 / (1u64 << 30) as f64
}

/// Run [`check_in_process`] in a child and require it to produce `expected`. The child's stderr
/// (which can name private declarations) goes to `log` only.
pub fn run(
    export: &Path,
    request: &Path,
    witness: &Path,
    expected: &PublicStatement,
    heap_limit: u64,
    log: &Path,
) -> Result<Estimate> {
    let exe = std::env::current_exe()?;
    let out = Command::new(exe)
        .arg("__precheck")
        .args([export, request, witness])
        .arg(heap_limit.to_string())
        .stdin(Stdio::null())
        .stderr(std::fs::File::create(log)?)
        .output()
        .context("cannot start the precheck")?;
    if out.status.code() == Some(heapsim::EXIT_OUT_OF_HEAP) {
        bail!(
            "the guest would run out of heap: checking this proof natively takes more than the \
             guest's {:.2} GiB under the guest's allocator. Nothing was proved; pass \
             --ignore-heap-estimate to run the guest anyway",
            gib(heap_limit)
        );
    }
    if !out.status.success() {
        bail!(
            "native precheck rejected the proof ({}); details in {}. Nothing was proved: the \
             in-guest checker would reject it too",
            out.status,
            log.display()
        );
    }
    let stdout = String::from_utf8_lossy(&out.stdout);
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

/// The child: check, then print the statement the guest would commit, as hex.
pub fn check_in_process(
    export: &Path,
    request: &Path,
    witness: &Path,
    heap_limit: u64,
) -> Result<()> {
    heapsim::start(heap_limit);
    let export = std::fs::read(export)?;
    let request = stmt::decode_request(&std::fs::read(request)?)?;
    let witness = stmt::decode_witness(&std::fs::read(witness)?)?;
    let statement = stmt::check_export(&request, &export, &witness)?;
    eprintln!("precheck passed");
    // Stop the model before the output below allocates.
    let stats = heapsim::stop();
    println!("{}", hex::encode(statement.encode()));
    println!("heap_peak={} bytes={}", stats.heap_peak, stats.bytes);
    Ok(())
}
