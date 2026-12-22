//! Native fast-fail before proving: the statement crate's `check_export`, the same code the guest
//! runs, over the exact guest input. Nobody trusts its result; it only saves a long proof the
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

use crate::stmt::{self, PublicStatement};

/// `test-faults` builds only: when set, the child copies its input to stderr, then never returns.
#[cfg(feature = "test-faults")]
pub const HANG_VAR: &str = "PICO_LEAN_PRECHECK_HANG";

/// Run [`check_in_process`] in a child and require it to produce `expected` within `limit`; past
/// that the child is killed. The child's stderr (which can name private declarations) goes to
/// `log` only.
pub fn run(
    export: &Path,
    request: &Path,
    witness: &Path,
    expected: &PublicStatement,
    log: &Path,
    limit: Duration,
) -> Result<()> {
    let exe = std::env::current_exe()?;
    let mut child = Command::new(exe);
    child
        .arg("__precheck")
        .args([export, request, witness])
        .stdin(Stdio::null())
        .stderr(std::fs::File::create(log)?);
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
    if !status.success() {
        bail!(
            "native precheck rejected the proof ({}); details in {}. Nothing was proved: the \
             in-guest checker would reject it too",
            status,
            log.display()
        );
    }
    let committed = hex::decode(String::from_utf8_lossy(&stdout).trim())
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
pub fn check_in_process(export: &Path, request: &Path, witness: &Path) -> Result<()> {
    let export = std::fs::read(export)?;
    #[cfg(feature = "test-faults")]
    if std::env::var_os(HANG_VAR).is_some() {
        eprintln!("{}", String::from_utf8_lossy(&export));
        loop {
            std::thread::park();
        }
    }
    let request = stmt::decode_request(&std::fs::read(request)?)?;
    let witness = stmt::decode_witness(&std::fs::read(witness)?)?;
    let statement = stmt::check_export(&request, &export, &witness)?;
    eprintln!("precheck passed");
    println!("{}", hex::encode(statement.encode()));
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
