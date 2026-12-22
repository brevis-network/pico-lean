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

use crate::stmt::{self, PublicStatement};

/// Run [`check_in_process`] in a child and require it to produce `expected`. The child's stderr
/// (which can name private declarations) goes to `log` only.
pub fn run(
    export: &Path,
    request: &Path,
    witness: &Path,
    expected: &PublicStatement,
    log: &Path,
) -> Result<()> {
    let exe = std::env::current_exe()?;
    let out = Command::new(exe)
        .arg("__precheck")
        .args([export, request, witness])
        .stdin(Stdio::null())
        .stderr(std::fs::File::create(log)?)
        .output()
        .context("cannot start the precheck")?;
    if !out.status.success() {
        bail!(
            "native precheck rejected the proof ({}); details in {}. Nothing was proved: the \
             in-guest checker would reject it too",
            out.status,
            log.display()
        );
    }
    let committed = hex::decode(String::from_utf8_lossy(&out.stdout).trim())
        .context("precheck printed no statement")?;
    ensure!(
        committed == expected.encode(),
        "native precheck accepted the proof, but for a different statement than the challenge's \
         (details in {}): the theorem's statement, the axiom whitelist or the public environment \
         does not match",
        log.display()
    );
    Ok(())
}

/// The child: check, then print the statement the guest would commit, as hex.
pub fn check_in_process(export: &Path, request: &Path, witness: &Path) -> Result<()> {
    let export = std::fs::read(export)?;
    let request = stmt::decode_request(&std::fs::read(request)?)?;
    let witness = stmt::decode_witness(&std::fs::read(witness)?)?;
    let statement = stmt::check_export(&request, &export, &witness)?;
    eprintln!("precheck passed");
    println!("{}", hex::encode(statement.encode()));
    Ok(())
}
