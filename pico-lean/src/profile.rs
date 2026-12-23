//! The profile run: the unsplit native check once more, measured declaration by declaration.
//!
//! `pico-lean __profile` runs the guest's own check in a child, as the precheck does, with two
//! differences: the heap model has no limit, so that an input too large for one guest run can be
//! measured at all, and the check runs on a thread with a deep stack. Through the observer the
//! statement crate offers to host builds it reads the allocator model's counters before and
//! after each private declaration. From these rows `table.rs` makes the cutter's table.
//!
//! The observer is told an index and nothing else, and the rows are kept in memory reserved
//! before the model starts, so the run requests what the guest requests.

use std::{path::Path, process::Command, time::Duration};

use anyhow::{bail, ensure, Context, Result};

use crate::{
    heapsim::{self, Mark},
    precheck,
    stmt::{self, CheckEvent},
};

/// The stack of the thread the profiled check runs on. The guest has 8 MiB; a check that is
/// deeper natively than this cannot be measured.
const STACK: usize = 1 << 30;

/// What the model counted around the check of one private declaration.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Row {
    /// The declaration's index in the export.
    pub index: u64,
    /// Bytes requested while it was checked.
    pub bytes: u64,
    /// Bytes live before its check, and the most live during it.
    pub live_before: u64,
    pub live_peak: u64,
    /// The model's bump pointer before and after.
    pub bump_before: u64,
    pub bump_after: u64,
    /// The deepest native stack during its check, in bytes.
    pub stack: u64,
}

/// One profile run.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Profile {
    /// The encoded statement the check returned.
    pub statement: Vec<u8>,
    /// The counters once the export was decoded and analysed, and once the witness and the
    /// rules were checked, just before type checking.
    pub loaded: Mark,
    pub ready: Mark,
    /// The whole run: the guest heap it would take, and the bytes it requested.
    pub heap_peak: u64,
    pub bytes: u64,
    /// One row per private declaration, in checked order.
    pub rows: Vec<Row>,
}

impl Profile {
    fn encode(&self) -> String {
        use std::fmt::Write;
        let mut out = String::new();
        let phase = |m: &Mark| format!("{} {} {}", m.bytes, m.bump, m.live);
        writeln!(out, "statement {}", hex::encode(&self.statement)).unwrap();
        writeln!(out, "total {} {}", self.heap_peak, self.bytes).unwrap();
        writeln!(out, "loaded {}", phase(&self.loaded)).unwrap();
        writeln!(out, "ready {}", phase(&self.ready)).unwrap();
        for r in &self.rows {
            writeln!(
                out,
                "row {} {} {} {} {} {} {}",
                r.index, r.bytes, r.live_before, r.live_peak, r.bump_before, r.bump_after, r.stack
            )
            .unwrap();
        }
        out
    }

    /// The profile a child wrote to `path`.
    pub fn read(path: &Path) -> Result<Self> {
        let text = std::fs::read_to_string(path)
            .with_context(|| format!("the profile wrote no `{}`", path.display()))?;
        Self::decode(&text).with_context(|| format!("`{}`", path.display()))
    }

    fn decode(text: &str) -> Result<Self> {
        let mut p = Profile::default();
        let mut seen = [false; 4];
        for line in text.lines() {
            let (kind, rest) = line.split_once(' ').context("a line without fields")?;
            let numbers = || -> Result<Vec<u64>> {
                rest.split(' ')
                    .map(|n| n.parse().with_context(|| format!("`{n}` is not a number")))
                    .collect()
            };
            let phase = |n: Vec<u64>| -> Result<Mark> {
                ensure!(n.len() == 3, "a phase line has three numbers");
                Ok(Mark {
                    bytes: n[0],
                    bump: n[1],
                    live: n[2],
                    ..Mark::default()
                })
            };
            match kind {
                "statement" => {
                    p.statement = hex::decode(rest)?;
                    seen[0] = true;
                }
                "total" => {
                    let n = numbers()?;
                    ensure!(n.len() == 2, "the total line has two numbers");
                    (p.heap_peak, p.bytes) = (n[0], n[1]);
                    seen[1] = true;
                }
                "loaded" => {
                    p.loaded = phase(numbers()?)?;
                    seen[2] = true;
                }
                "ready" => {
                    p.ready = phase(numbers()?)?;
                    seen[3] = true;
                }
                "row" => {
                    let n = numbers()?;
                    ensure!(n.len() == 7, "a row has seven numbers");
                    p.rows.push(Row {
                        index: n[0],
                        bytes: n[1],
                        live_before: n[2],
                        live_peak: n[3],
                        bump_before: n[4],
                        bump_after: n[5],
                        stack: n[6],
                    });
                }
                other => bail!("unknown line `{other}`"),
            }
        }
        ensure!(seen == [true; 4], "the profile is incomplete");
        Ok(p)
    }
}

/// Run [`profile_in_process`] in a child on the unsplit guest input and read its rows from
/// `out`. The child is stopped after `limit`. Its stderr, which can name private declarations,
/// goes to `log` only.
pub fn run(
    export: &Path,
    request: &Path,
    witness: &Path,
    out: &Path,
    log: &Path,
    limit: Duration,
) -> Result<Profile> {
    let mut child = Command::new(std::env::current_exe()?);
    child
        .arg("__profile")
        .args([export, request, witness, out])
        .stdin(std::process::Stdio::null())
        .stderr(std::fs::File::create(log)?);
    let Some((status, _)) =
        precheck::output_within(&mut child, limit).context("cannot run the profile")?
    else {
        bail!(
            "the native check timed out after {} s and was stopped; details in {} (private). \
             Nothing was proved. If the proof needs longer, raise --precheck-timeout <SECONDS>",
            limit.as_secs(),
            log.display()
        );
    };
    ensure!(
        status.success(),
        "native precheck rejected the proof ({status}); details in {}. Nothing was proved: the \
         in-guest checker would reject it too",
        log.display()
    );
    Profile::read(out)
}

/// The child: the unsplit check under the allocator model without a limit, measured around each
/// private declaration; the profile goes to `out`.
pub fn profile_in_process(export: &Path, request: &Path, witness: &Path, out: &Path) -> Result<()> {
    // One row per private name at most. Counted, and the rows reserved, before the model starts.
    let private = stmt::decode_witness(&std::fs::read(witness)?)?
        .private
        .len();
    let mut rows: Vec<Row> = Vec::with_capacity(private);
    let (export, request, witness) = (export.to_owned(), request.to_owned(), witness.to_owned());
    let check = move || -> Result<Profile> {
        let (mut loaded, mut ready, mut before) =
            (Mark::default(), Mark::default(), Mark::default());
        heapsim::start(0);
        heapsim::track_stack(STACK);
        let export = std::fs::read(export)?;
        let request = stmt::decode_request(&std::fs::read(request)?)?;
        let witness = stmt::decode_witness(&std::fs::read(witness)?)?;
        let statement =
            stmt::check_export_binary_observed(&request, &export, &witness, &mut |event| {
                let now = heapsim::mark();
                match event {
                    CheckEvent::Loaded => loaded = now,
                    CheckEvent::Ready => ready = now,
                    CheckEvent::Before(_) => before = now,
                    // Within the reserved capacity, so this does not reach the allocator.
                    CheckEvent::After(index) => rows.push(Row {
                        index: index as u64,
                        bytes: now.bytes - before.bytes,
                        live_before: before.live,
                        live_peak: now.live_peak,
                        bump_before: before.bump,
                        bump_after: now.bump,
                        stack: now.stack,
                    }),
                }
            })?;
        let stats = heapsim::stop();
        Ok(Profile {
            statement: statement.encode(),
            loaded,
            ready,
            heap_peak: stats.heap_peak,
            bytes: stats.bytes,
            rows,
        })
    };
    let thread = std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(check)
        .context("cannot start the profile thread")?;
    let profile = match thread.join() {
        Ok(result) => result?,
        // A type error: nanoda's panic has printed its message.
        Err(_) => std::process::exit(101),
    };
    eprintln!("profile: the check passed");
    std::fs::write(out, profile.encode())?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_profile_reads_back_as_written_and_a_cut_off_one_is_refused() {
        let p = Profile {
            statement: vec![2, 0, 0, 0, 9],
            loaded: Mark {
                bytes: 10,
                bump: 20,
                live: 5,
                ..Mark::default()
            },
            ready: Mark {
                bytes: 30,
                bump: 40,
                live: 6,
                ..Mark::default()
            },
            heap_peak: 99,
            bytes: 1234,
            rows: vec![
                Row {
                    index: 3,
                    bytes: 100,
                    live_before: 6,
                    live_peak: 60,
                    bump_before: 40,
                    bump_after: 90,
                    stack: 4096,
                },
                Row {
                    index: 7,
                    ..Row::default()
                },
            ],
        };
        let text = p.encode();
        assert_eq!(Profile::decode(&text).unwrap(), p);
        // Without its `ready` line the file is not a profile.
        let cut: String = text
            .lines()
            .filter(|l| !l.starts_with("ready"))
            .map(|l| format!("{l}\n"))
            .collect();
        assert!(Profile::decode(&cut).is_err());
        assert!(Profile::decode(&text.replace("row 3 100", "row 3 x")).is_err());
        assert!(Profile::decode(&text.replace("row 7 0", "row 7")).is_err());
    }
}
