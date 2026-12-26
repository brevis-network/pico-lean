//! The profile run: the unsplit native check once more, measured declaration by declaration.
//!
//! `pico-lean __profile` runs the guest's own check in a child, as the precheck does, with two
//! differences: the heap model has no limit, so that an input too large for one guest run can be
//! measured at all, and the check runs on a thread with a deep stack. Through the observer the
//! statement crate offers to host builds it reads the allocator model's counters before and
//! after each private declaration. From these rows `table.rs` makes the cutter's table.
//!
//! It also records which declarations each check looks up in the environment, through the
//! recorder the vendored checker has in host builds: a leaf has to be given those and no others.
//!
//! The observer is told an index and nothing else, the rows and the recorder's memory are
//! reserved before the model starts, and the lookups go straight to a file, so the run requests
//! what the guest requests.
//!
//! The check is the statement crate's, with the settings the guests are built with: whether a
//! checked theorem counts as an axiom from then on is a constant of that crate, which this run,
//! the precheck and the leaf checks all take by calling its functions and never set themselves.
//! So a check looks up here what it looks up in a leaf.

use std::{
    io::Write,
    path::{Path, PathBuf},
    time::Duration,
};

use anyhow::{bail, ensure, Context, Result};

use crate::{
    heapsim::{self, Mark},
    precheck,
    stmt::{self, pubenv::lookup::Lookups, CheckEvent},
};

/// The stack of the thread the profiled check runs on. The guest has 8 MiB; a check that is
/// deeper natively than this cannot be measured.
const STACK: usize = 1 << 30;

/// What the model counted around the check of one private declaration.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Row {
    /// The declaration's index in the export.
    pub index: u64,
    /// Bytes requested while it was checked, and in how many requests.
    pub bytes: u64,
    pub requests: u64,
    /// Bytes live before its check, and the most live during it.
    pub live_before: u64,
    pub live_peak: u64,
    /// The model's bump pointer before and after.
    pub bump_before: u64,
    pub bump_after: u64,
    /// The deepest native stack during its check, in bytes.
    pub stack: u64,
    /// Host-recorded `TypeChecker::eval` steps during its check (`0` when unrecorded).
    pub eval_steps: u64,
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
    /// The whole run: the guest heap it would take, the bytes it requested, in how many requests.
    pub heap_peak: u64,
    pub bytes: u64,
    pub requests: u64,
    /// One row per private declaration, in checked order.
    pub rows: Vec<Row>,
    /// Per row: the declarations its check looked up, by their index in the export.
    pub lookups: Vec<Vec<u32>>,
}

impl Profile {
    fn encode(&self) -> String {
        use std::fmt::Write;
        let mut out = String::new();
        let phase = |m: &Mark| format!("{} {} {} {}", m.bytes, m.requests, m.bump, m.live);
        writeln!(out, "statement {}", hex::encode(&self.statement)).unwrap();
        writeln!(
            out,
            "total {} {} {}",
            self.heap_peak, self.bytes, self.requests
        )
        .unwrap();
        writeln!(out, "loaded {}", phase(&self.loaded)).unwrap();
        writeln!(out, "ready {}", phase(&self.ready)).unwrap();
        for r in &self.rows {
            if r.eval_steps == 0 {
                writeln!(
                    out,
                    "row {} {} {} {} {} {} {} {}",
                    r.index,
                    r.bytes,
                    r.requests,
                    r.live_before,
                    r.live_peak,
                    r.bump_before,
                    r.bump_after,
                    r.stack
                )
                .unwrap();
            } else {
                writeln!(
                    out,
                    "row {} {} {} {} {} {} {} {} {}",
                    r.index,
                    r.bytes,
                    r.requests,
                    r.live_before,
                    r.live_peak,
                    r.bump_before,
                    r.bump_after,
                    r.stack,
                    r.eval_steps
                )
                .unwrap();
            }
        }
        out
    }

    /// The profile a child wrote to `path`, with the lookups it wrote beside it.
    pub fn read(path: &Path) -> Result<Self> {
        let text = std::fs::read_to_string(path)
            .with_context(|| format!("the profile wrote no `{}`", path.display()))?;
        let mut profile = Self::decode(&text).with_context(|| format!("`{}`", path.display()))?;
        let lookups = lookups_path(path);
        let bytes = std::fs::read(&lookups)
            .with_context(|| format!("the profile wrote no `{}`", lookups.display()))?;
        profile.lookups = decode_lookups(&bytes, &profile.rows)
            .with_context(|| format!("`{}`", lookups.display()))?;
        Ok(profile)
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
                ensure!(n.len() == 4, "a phase line has four numbers");
                Ok(Mark {
                    bytes: n[0],
                    requests: n[1],
                    bump: n[2],
                    live: n[3],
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
                    ensure!(n.len() == 3, "the total line has three numbers");
                    (p.heap_peak, p.bytes, p.requests) = (n[0], n[1], n[2]);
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
                    ensure!(
                        n.len() == 8 || n.len() == 9,
                        "a row has eight or nine numbers"
                    );
                    p.rows.push(Row {
                        index: n[0],
                        bytes: n[1],
                        requests: n[2],
                        live_before: n[3],
                        live_peak: n[4],
                        bump_before: n[5],
                        bump_after: n[6],
                        stack: n[7],
                        eval_steps: n.get(8).copied().unwrap_or(0),
                    });
                }
                other => bail!("unknown line `{other}`"),
            }
        }
        ensure!(seen == [true; 4], "the profile is incomplete");
        Ok(p)
    }
}

/// Where the lookups of the profile at `profile` are: one record per checked declaration.
pub(crate) fn lookups_path(profile: &Path) -> PathBuf {
    let mut name = profile.as_os_str().to_owned();
    name.push(".lookups");
    PathBuf::from(name)
}

/// One record of the lookups file: the index of the declaration that was checked, how many
/// declarations its check looked up, and their indices, all `u32` little-endian. Written in
/// pieces from a buffer on the stack: nothing here reaches the allocator.
fn write_lookups(mut file: &std::fs::File, checked: u32, found: &[u32]) -> std::io::Result<()> {
    let mut buffer = [0u8; 4096];
    let mut used = 0;
    let header = [checked, found.len() as u32];
    for word in header.iter().chain(found) {
        if used == buffer.len() {
            file.write_all(&buffer)?;
            used = 0;
        }
        buffer[used..used + 4].copy_from_slice(&word.to_le_bytes());
        used += 4;
    }
    file.write_all(&buffer[..used])
}

/// The lookups of every row, from the file [`write_lookups`] wrote: its records must be those of
/// `rows`, in order.
fn decode_lookups(bytes: &[u8], rows: &[Row]) -> Result<Vec<Vec<u32>>> {
    let (words, rest) = bytes.as_chunks::<4>();
    ensure!(rest.is_empty(), "a cut-off word");
    let mut words = words.iter().map(|w| u32::from_le_bytes(*w));
    let mut out = Vec::with_capacity(rows.len());
    for row in rows {
        let (checked, count) = (words.next(), words.next());
        ensure!(
            checked.map(u64::from) == Some(row.index),
            "a record for another declaration than the profile's row"
        );
        let found: Vec<u32> = words.by_ref().take(count.unwrap_or(0) as usize).collect();
        ensure!(Some(found.len() as u32) == count, "a cut-off record");
        out.push(found);
    }
    ensure!(words.next().is_none(), "records past the profile's rows");
    Ok(out)
}

/// Run [`profile_in_process`] in a child on the unsplit guest input and read its rows from
/// `out`. The child is stopped after `limit`. Its stderr, which can name private declarations,
/// goes to `log` only.
///
/// `heap`: the heap of the guest that checks a leaf, 0 for none. The profile has no limit on
/// the run, but a declaration whose own check moves the model's pointer by more than that heap
/// ends it at once, with the error [`precheck::OneDeclarationOverHeap`]: no leaf could hold it.
fn finish_child(
    status: std::process::ExitStatus,
    stdout: &[u8],
    out: &Path,
    log: &Path,
    heap: u64,
) -> Result<Profile> {
    if status.code() == Some(heapsim::EXIT_ONE_DECLARATION_OVER_HEAP) {
        let at = precheck::Progress::read(&precheck::Progress::path_for(out));
        return Err(precheck::OneDeclarationOverHeap::read(stdout, heap, at).into());
    }
    precheck::not_a_verdict(status, "the native check")?;
    if !status.success() {
        return Err(anyhow::Error::new(precheck::Rejected {
            status,
            log: log.to_path_buf(),
            at: precheck::Progress::read(&precheck::Progress::path_for(out)),
        }));
    }
    Profile::read(out)
}

pub fn run(
    export: &Path,
    request: &Path,
    witness: &Path,
    out: &Path,
    log: &Path,
    limit: Duration,
    heap: u64,
) -> Result<Profile> {
    let mut child = precheck::child_of_this_process(&std::env::current_exe()?);
    child
        .arg("__profile")
        .args([export, request, witness, out])
        .arg(heap.to_string())
        .stdin(std::process::Stdio::null())
        .stderr(std::fs::File::create(log)?);
    let Some((status, stdout)) =
        precheck::output_within(&mut child, limit).context("cannot run the profile")?
    else {
        return Err(crate::advice::Kind::Timeout.of(anyhow::anyhow!(
            "the native check timed out after {} s and was stopped; details in {} (private). \
             Nothing was proved. If the proof needs longer, raise --precheck-timeout <SECONDS>",
            limit.as_secs(),
            log.display()
        )));
    };
    finish_child(status, &stdout, out, log, heap)
}

/// Like [`run`], but polls `cancel` so a speculative profile started during `--split auto`
/// precheck can be terminated immediately (`None`) when the proof settles without splitting.
pub fn run_cancellable(
    input: precheck::Input<'_>,
    out: &Path,
    log: &Path,
    limit: Duration,
    heap: u64,
    cancel: &std::sync::atomic::AtomicBool,
) -> Option<Result<Profile>> {
    use std::{
        io::Read,
        process::Stdio,
        sync::{atomic::Ordering, mpsc},
        time::Instant,
    };

    if cancel.load(Ordering::Relaxed) {
        return None;
    }
    let exe = match std::env::current_exe() {
        Ok(e) => e,
        Err(e) => return Some(Err(e.into())),
    };
    let log_file = match std::fs::File::create(log) {
        Ok(f) => f,
        Err(e) => return Some(Err(e.into())),
    };
    let mut cmd = precheck::child_of_this_process(&exe);
    cmd.arg("__profile")
        .args([input.export, input.request, input.witness, out])
        .arg(heap.to_string())
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(log_file);
    let mut child = match cmd.spawn().context("cannot run the profile") {
        Ok(c) => c,
        Err(e) => return Some(Err(e)),
    };
    let mut pipe = child.stdout.take().expect("stdout is piped");
    let (tx, rx) = mpsc::channel();
    std::thread::spawn(move || {
        let mut buf = Vec::new();
        let res = pipe.read_to_end(&mut buf).map(|_| buf);
        let _ = tx.send(res);
    });
    let start = Instant::now();
    let poll = Duration::from_millis(50);
    loop {
        if cancel.load(Ordering::Relaxed) {
            let _ = child.kill();
            let _ = child.wait();
            return None;
        }
        let elapsed = start.elapsed();
        if elapsed >= limit {
            let _ = child.kill();
            let _ = child.wait();
            return Some(Err(crate::advice::Kind::Timeout.of(anyhow::anyhow!(
                "the native check timed out after {} s and was stopped; details in {} (private). \
                 Nothing was proved. If the proof needs longer, raise --precheck-timeout <SECONDS>",
                limit.as_secs(),
                log.display()
            ))));
        }
        let wait_for = poll.min(limit - elapsed);
        match rx.recv_timeout(wait_for) {
            Ok(read) => {
                let status = match child.wait() {
                    Ok(s) => s,
                    Err(e) => return Some(Err(e.into())),
                };
                if cancel.load(Ordering::Relaxed) {
                    return None;
                }
                let stdout = match read {
                    Ok(b) => b,
                    Err(e) => return Some(Err(e.into())),
                };
                return Some(finish_child(status, &stdout, out, log, heap));
            }
            Err(mpsc::RecvTimeoutError::Timeout) => continue,
            Err(mpsc::RecvTimeoutError::Disconnected) => {
                let _ = child.kill();
                let _ = child.wait();
                return None;
            }
        }
    }
}

/// The child: the single check with a checked theorem sealed from then on, as every leaf checks,
/// under the allocator model without a limit, measured around each private declaration; the
/// profile goes to `out`, the lookups of every check beside it. So a proof the leaves would
/// refuse is refused here, before anything is cut.
pub fn profile_in_process(
    export: &Path,
    request: &Path,
    witness: &Path,
    out: &Path,
    heap: u64,
) -> Result<()> {
    precheck::end_with_parent();
    // One witness entry per declaration name, and at most one row per private name. Counted, and
    // the rows and the recorder reserved, before the model starts.
    let (public, private) = {
        let w = stmt::decode_witness(&std::fs::read(witness)?)?;
        (w.public.len(), w.private.len())
    };
    let mut rows: Vec<Row> = Vec::with_capacity(private);
    let mut lookups = Lookups::new(public + private);
    let lookups_file = std::fs::File::create(lookups_path(out))?;
    let progress = precheck::Progress::create(&precheck::Progress::path_for(out))?;
    let (export, request, witness) = (export.to_owned(), request.to_owned(), witness.to_owned());
    let check = move || -> Result<Profile> {
        let (mut loaded, mut ready, mut before) =
            (Mark::default(), Mark::default(), Mark::default());
        let mut written = Ok(());
        // No limit on the run; one whole heap for each declaration's own check.
        heapsim::start_with(0, heap);
        heapsim::track_stack(STACK);
        let export = std::fs::read(export)?;
        let request = stmt::decode_request(&std::fs::read(request)?)?;
        let witness = stmt::decode_witness(&std::fs::read(witness)?)?;
        let statement = lookups.record(|| {
            stmt::check_export_binary_sealed_observed(&request, &export, &witness, &mut |event| {
                progress.follow(event);
                let now = heapsim::mark();
                match event {
                    CheckEvent::Loaded => loaded = now,
                    CheckEvent::Ready => ready = now,
                    CheckEvent::Before(_) => {
                        // What was looked up before this check is not this check's.
                        Lookups::take_with_steps(|_, _| {});
                        before = now;
                        heapsim::enter_check();
                    }
                    CheckEvent::After(index) => {
                        heapsim::leave_check();
                        let mut eval_steps = 0u64;
                        Lookups::take_with_steps(|found, steps| {
                            eval_steps = steps;
                            let record = write_lookups(&lookups_file, index as u32, found);
                            if written.is_ok() {
                                written = record;
                            }
                        });
                        // Within the reserved capacity, so this does not reach the allocator.
                        rows.push(Row {
                            index: index as u64,
                            bytes: now.bytes - before.bytes,
                            requests: now.requests - before.requests,
                            live_before: before.live,
                            live_peak: now.live_peak,
                            bump_before: before.bump,
                            bump_after: now.bump,
                            stack: now.stack,
                            eval_steps,
                        })
                    }
                }
            })
        })?;
        let stats = heapsim::stop();
        written.context("cannot write the lookups")?;
        Ok(Profile {
            statement: statement.encode(),
            loaded,
            ready,
            heap_peak: stats.heap_peak,
            bytes: stats.bytes,
            requests: stats.requests,
            rows,
            lookups: Vec::new(),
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

    fn profile() -> Profile {
        Profile {
            statement: vec![2, 0, 0, 0, 9],
            loaded: Mark {
                bytes: 10,
                requests: 3,
                bump: 20,
                live: 5,
                ..Mark::default()
            },
            ready: Mark {
                bytes: 30,
                requests: 4,
                bump: 40,
                live: 6,
                ..Mark::default()
            },
            heap_peak: 99,
            bytes: 1234,
            requests: 56,
            rows: vec![
                Row {
                    index: 3,
                    bytes: 100,
                    requests: 7,
                    live_before: 6,
                    live_peak: 60,
                    bump_before: 40,
                    bump_after: 90,
                    stack: 4096,
                    eval_steps: 0,
                },
                Row {
                    index: 7,
                    ..Row::default()
                },
            ],
            lookups: vec![],
        }
    }

    #[test]
    fn a_profile_reads_back_as_written_and_a_cut_off_one_is_refused() {
        let p = profile();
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

    #[test]
    fn the_lookups_of_every_check_read_back_beside_the_profile() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("profile.txt");
        let mut p = profile();
        std::fs::write(&path, p.encode()).unwrap();
        // More lookups than one buffer holds, to cross its edge.
        let many: Vec<u32> = (0..3000).collect();
        let file = std::fs::File::create(lookups_path(&path)).unwrap();
        write_lookups(&file, 3, &many).unwrap();
        write_lookups(&file, 7, &[5, 1]).unwrap();
        drop(file);
        p.lookups = vec![many, vec![5, 1]];
        assert_eq!(Profile::read(&path).unwrap(), p);
        // A record for a declaration the profile has no row for, in order, is refused.
        let file = std::fs::File::create(lookups_path(&path)).unwrap();
        write_lookups(&file, 7, &[5]).unwrap();
        write_lookups(&file, 3, &[]).unwrap();
        drop(file);
        assert!(Profile::read(&path).is_err());
        // So is a file that stops inside a record, and one with a record too many.
        let whole = {
            let file = std::fs::File::create(lookups_path(&path)).unwrap();
            write_lookups(&file, 3, &[9, 8]).unwrap();
            write_lookups(&file, 7, &[]).unwrap();
            std::fs::read(lookups_path(&path)).unwrap()
        };
        assert_eq!(Profile::read(&path).unwrap().lookups, [vec![9, 8], vec![]]);
        std::fs::write(lookups_path(&path), &whole[..12]).unwrap();
        assert!(Profile::read(&path).is_err());
        let mut longer = whole.clone();
        longer.extend_from_slice(&[0; 8]);
        std::fs::write(lookups_path(&path), longer).unwrap();
        assert!(Profile::read(&path).is_err());
    }
}
