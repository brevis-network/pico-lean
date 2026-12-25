//! Native fast-fail before proving: the check of the chosen guest (`Checker::check`), the same code
//! the guest runs, over the exact guest input. Nobody trusts its result; it only saves a long proof the
//! guest would reject.
//!
//! nanoda panics on ill-typed input and exits the process on some records (unsafe/partial
//! definitions), so the check runs in a child process: `pico-lean __precheck`.

use std::{
    io::Read,
    path::{Path, PathBuf},
    process::{Command, ExitStatus, Stdio},
    sync::mpsc::{self, RecvTimeoutError},
    time::Duration,
};

use anyhow::{anyhow, bail, ensure, Context, Result};

use crate::{
    advice::Kind,
    checker::Checker,
    heapsim,
    stmt::{self, pubenv::lookup::Lookups, CheckEvent, PublicStatement},
};

/// What the precheck child measured, from which the guest's cost is estimated.
#[derive(Clone, Copy, Debug, Default)]
pub struct Estimate {
    /// Guest heap the check takes, under a model of the guest's allocator.
    pub heap_peak: u64,
    /// Bytes requested during the check, and in how many requests.
    pub bytes: u64,
    pub requests: u64,
    /// Those of them made before type checking started: reading, decoding and hashing the
    /// export, and checking the witness.
    pub load_bytes: u64,
    pub load_requests: u64,
    /// Host-recorded `TypeChecker::eval` steps once type checking started (`0` when unrecorded).
    pub eval_steps: u64,
}

impl Estimate {
    pub(crate) fn parse(line: &str) -> Option<Self> {
        let mut e = Estimate::default();
        for kv in line.split_whitespace() {
            let (k, v) = kv.split_once('=')?;
            let v: u64 = v.parse().ok()?;
            match k {
                "heap_peak" => e.heap_peak = v,
                "bytes" => e.bytes = v,
                "requests" => e.requests = v,
                "load_bytes" => e.load_bytes = v,
                "load_requests" => e.load_requests = v,
                "eval_steps" => e.eval_steps = v,
                _ => {}
            }
        }
        Some(e)
    }

    /// What the checks asked of the allocator once type checking had started: bytes, requests.
    pub fn checks(&self) -> (u64, u64) {
        (
            self.bytes.saturating_sub(self.load_bytes),
            self.requests.saturating_sub(self.load_requests),
        )
    }

    /// The line a check child prints for [`Estimate::parse`].
    pub(crate) fn line(&self) -> String {
        if self.eval_steps == 0 {
            format!(
                "heap_peak={} bytes={} requests={} load_bytes={} load_requests={}",
                self.heap_peak, self.bytes, self.requests, self.load_bytes, self.load_requests
            )
        } else {
            format!(
                "heap_peak={} bytes={} requests={} load_bytes={} load_requests={} eval_steps={}",
                self.heap_peak,
                self.bytes,
                self.requests,
                self.load_bytes,
                self.load_requests,
                self.eval_steps
            )
        }
    }

    /// What the model counted: `stats` for the whole check, `ready` when type checking started,
    /// and `eval_steps` during type checking.
    pub(crate) fn of_with_steps(
        stats: heapsim::Stats,
        ready: heapsim::Mark,
        eval_steps: u64,
    ) -> Self {
        Estimate {
            heap_peak: stats.heap_peak,
            bytes: stats.bytes,
            requests: stats.requests,
            load_bytes: ready.bytes,
            load_requests: ready.requests,
            eval_steps,
        }
    }
}

/// The native check refused the proof: the child ended without success, and not on the heap.
#[derive(Debug)]
pub struct Rejected {
    pub status: ExitStatus,
    /// The child's stderr. Private.
    pub log: PathBuf,
    /// The index, in the export, of the declaration that was being checked.
    pub at: Option<u64>,
}

impl std::fmt::Display for Rejected {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "native precheck rejected the proof ({}); details in {}. Nothing was proved: the \
             in-guest checker would reject it too",
            self.status,
            self.log.display()
        )
    }
}

impl std::error::Error for Rejected {}

/// The file in which a check child keeps the index of the declaration it is checking, so that
/// its parent can name the declaration a refused or interrupted check stopped at. Opened before
/// the heap model starts; a note is one write and requests no memory.
pub struct Progress(std::fs::File);

/// No declaration is being checked.
const IDLE: u64 = u64::MAX;

impl Progress {
    pub fn create(path: &Path) -> Result<Self> {
        let progress = Progress(std::fs::File::create(path)?);
        progress.write(IDLE);
        Ok(progress)
    }

    fn write(&self, index: u64) {
        use std::os::unix::fs::FileExt;
        let _ = self.0.write_all_at(&index.to_le_bytes(), 0);
    }

    /// Follow a check: note the declaration each `Before` names, and that none is in check
    /// after each `After`.
    pub fn follow(&self, event: CheckEvent) {
        match event {
            CheckEvent::Before(index) => self.write(index as u64),
            CheckEvent::After(_) => self.write(IDLE),
            CheckEvent::Loaded | CheckEvent::Ready => {}
        }
    }

    /// Beside a child's log.
    pub fn path_for(log: &Path) -> PathBuf {
        let mut name = log.as_os_str().to_owned();
        name.push(".progress");
        PathBuf::from(name)
    }

    /// The declaration that was in check when the child that wrote `path` ended.
    pub fn read(path: &Path) -> Option<u64> {
        let bytes = std::fs::read(path).ok()?;
        Some(u64::from_le_bytes(bytes.try_into().ok()?)).filter(|&i| i != IDLE)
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

/// How a precheck that did not reject the proof ended.
#[derive(Clone, Copy, Debug)]
pub enum Outcome {
    /// The check passed, for the expected statement.
    Passed(Estimate),
    /// The check takes more than the guest's heap under the guest's allocator.
    OutOfHeap,
}

impl Outcome {
    /// The estimate of a check that fits one run of the guest, whose heap is `heap_limit`
    /// bytes; a check over the heap is an error.
    pub fn in_one_run(self, heap_limit: u64) -> Result<Estimate> {
        match self {
            Outcome::Passed(estimate) => Ok(estimate),
            Outcome::OutOfHeap => bail!(
                "{}, or pass --split auto to have it checked in several parts",
                OverHeap(heap_limit)
            ),
        }
    }
}

/// The error of a check over the guest's heap of this many bytes: what [`run_bytes`] returns,
/// and what [`run`] turns into [`Outcome::OutOfHeap`].
#[derive(Debug)]
pub struct OverHeap(pub u64);

impl std::fmt::Display for OverHeap {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "the guest would run out of heap: checking this proof natively takes more than the \
             guest's {:.2} GiB under the guest's allocator. Nothing was proved; pass \
             --ignore-heap-estimate to run the guest anyway",
            gib(self.0)
        )
    }
}

impl std::error::Error for OverHeap {}

/// The check of one declaration alone needs more than the guest's whole heap: the allocator
/// model's measurement (`heapsim`), not an estimate. No cut of the proof helps, so this is a
/// refusal in every mode, for one run and for a proof made in several parts alike.
#[derive(Debug)]
pub struct OneDeclarationOverHeap {
    /// What the declaration's check had taken of new heap when it was stopped, with the request
    /// that crossed the line: a lower bound of what it needs.
    pub needs: u64,
    /// The guest's whole heap.
    pub heap: u64,
    /// The index, in the export, of the declaration.
    pub at: Option<u64>,
}

impl OneDeclarationOverHeap {
    /// From what a check child printed before it ended with
    /// [`heapsim::EXIT_ONE_DECLARATION_OVER_HEAP`]; `heap` is the guest's heap as the parent
    /// knows it, for a child that printed nothing readable.
    pub fn read(stdout: &[u8], heap: u64, at: Option<u64>) -> Self {
        let stdout = String::from_utf8_lossy(stdout);
        let line = stdout
            .lines()
            .find(|line| line.starts_with(heapsim::ALONE_LINE))
            .unwrap_or("");
        let field = |key: &str| -> Option<u64> {
            let mut fields = line.split_whitespace().filter_map(|kv| kv.split_once('='));
            fields.find(|(k, _)| *k == key)?.1.parse().ok()
        };
        let heap = field("heap").unwrap_or(heap);
        let needs = match (field("moved"), field("asked")) {
            (Some(moved), Some(asked)) => moved.saturating_add(asked),
            _ => heap.saturating_add(1),
        };
        OneDeclarationOverHeap { needs, heap, at }
    }
}

impl std::fmt::Display for OneDeclarationOverHeap {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "the guest would run out of heap on one declaration alone: its check needs at least \
             {} MiB of guest heap by itself, and the guest has {} MiB. Making the proof in \
             several parts does not help, since every part has the same heap: the proof has to \
             change. Make that declaration cheaper to check or split it into lemmas, or, if it \
             may be public, name its module with --public-module. Nothing was proved",
            self.needs.div_ceil(1 << 20),
            self.heap >> 20
        )
    }
}

impl std::error::Error for OneDeclarationOverHeap {}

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
) -> Result<Outcome> {
    let progress = Progress::path_for(log);
    match run_bytes(
        input,
        &expected.encode(),
        heap_limit,
        checker,
        log,
        limit,
        Some(&progress),
    ) {
        Ok(estimate) => Ok(Outcome::Passed(estimate)),
        Err(e) if e.is::<OverHeap>() => Ok(Outcome::OutOfHeap),
        Err(e) => Err(e),
    }
}

/// Run [`check_in_process`] in a child and require its committed bytes to equal
/// `expected_committed`. A check over the heap is the error [`OverHeap`].
fn run_bytes(
    input: Input<'_>,
    expected_committed: &[u8],
    heap_limit: u64,
    checker: Checker,
    log: &Path,
    limit: Duration,
    progress: Option<&Path>,
) -> Result<Estimate> {
    let mut child = child_of_this_process(&std::env::current_exe()?);
    child
        .arg("__precheck")
        .args([input.export, input.request, input.witness])
        .arg(heap_limit.to_string())
        .arg(checker.name())
        .args(progress)
        .stdin(Stdio::null())
        .stderr(std::fs::File::create(log)?);
    // A killed child has no exit code, so a timeout never reads as the heap exit below.
    let Some((status, stdout)) =
        output_within(&mut child, limit).context("cannot run the precheck")?
    else {
        return Err(Kind::Timeout.of(anyhow!(
            "native precheck timed out after {} s and was stopped; details in {} (private). \
             Nothing was proved. If the proof needs longer, raise --precheck-timeout <SECONDS>",
            limit.as_secs(),
            log.display()
        )));
    };
    if status.code() == Some(heapsim::EXIT_OUT_OF_HEAP) {
        return Err(OverHeap(heap_limit).into());
    }
    if status.code() == Some(heapsim::EXIT_ONE_DECLARATION_OVER_HEAP) {
        let at = progress.and_then(Progress::read);
        return Err(OneDeclarationOverHeap::read(&stdout, heap_limit, at).into());
    }
    not_a_verdict(status, "the native precheck")?;
    if !status.success() {
        return Err(anyhow::Error::new(Rejected {
            status,
            log: log.to_path_buf(),
            at: progress.and_then(Progress::read),
        }));
    }
    let stdout = String::from_utf8_lossy(&stdout);
    let mut lines = stdout.lines();
    let committed =
        hex::decode(lines.next().unwrap_or("").trim()).context("precheck printed no statement")?;
    let estimate = lines
        .next()
        .and_then(Estimate::parse)
        .context("precheck printed no estimate")?;
    if committed != expected_committed {
        return Err(Kind::OtherStatement.of(anyhow!(
            "native precheck accepted the proof, but for a different statement than the \
             challenge's (details in {}): the theorem's statement, the axiom whitelist or the \
             public environment does not match",
            log.display()
        )));
    }
    Ok(estimate)
}

/// The command's exit status and stdout, or `None` if it was still running at `limit` and was
/// killed. The end of its stdout is what signals the exit.
pub(crate) fn output_within(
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

/// The variable in which a `pico-lean` hands its own process id to a child it starts.
pub(crate) const PARENT_VAR: &str = "PICO_LEAN_PARENT_PID";

/// The exit status of a child that found, as it started, that the `pico-lean` that started it
/// is no longer its parent. A status of its own, beside the heap exits of `heapsim`: the child
/// did none of its work, so its end is no verdict on a proof ([`not_a_verdict`]).
pub const EXIT_PARENT_GONE: i32 = 77;

/// `exe`, which is this program, as a child of this process: the command every child of
/// `pico-lean` is started with. It hands the child this process's id, which
/// [`end_with_parent`] holds the child's parent against.
pub fn child_of_this_process(exe: &Path) -> Command {
    let mut child = Command::new(exe);
    child.env(PARENT_VAR, std::process::id().to_string());
    child
}

/// Whether the process that started this one is gone: it handed over the id `handed`, and the
/// parent of this process is now `parent`. Without an id there is nothing to tell by.
#[cfg(any(target_os = "linux", test))]
fn parent_is_gone(handed: Option<u32>, parent: u32) -> bool {
    handed.is_some_and(|started_by| started_by != parent)
}

/// For a child of `pico-lean`, first thing: end with the parent. A check or an emulation runs
/// for minutes. A parent that is killed by its process id, not from the terminal (which reaches
/// the whole group), would leave it running, and it would later write a leaf's files under
/// another run on the same directory. On Linux the kernel is asked to kill this process when
/// the thread that started it ends, which waits for it; elsewhere nothing is done.
///
/// The request covers a parent that ends after it was made. A parent that ended before is
/// told by its process id, which it handed over ([`child_of_this_process`]): the parent of a
/// process is the one that started it for as long as that one lives, and whoever inherits it
/// afterwards. The cases:
/// - The parent is alive: the parent's id is the one handed over, whatever it is. The child
///   goes on.
/// - The parent is process 1, as `pico-lean` is when it is the entry point of a container: the
///   id handed over is 1, and so is the parent's. The child goes on. It cannot outlive such a
///   parent: when process 1 ends, the kernel ends every process of its namespace.
/// - The parent ended before the request: the child was handed on to process 1 or to a
///   subreaper. Either is an ancestor that was alive while the parent was, so its id is not
///   the parent's: the ids differ, and the child ends with [`EXIT_PARENT_GONE`].
/// - A child of a child: the id names the process that started this one, never one further
///   up. Every `pico-lean` that starts a child hands over its own id, and a child takes the
///   variable out of its environment once it is read, so nothing it starts inherits it.
/// - No id was handed over (a hidden command run by hand): there is nothing to tell by, and
///   only the kernel's request stands.
///
/// The children are the hidden commands, and a `prove-leaf` that another `pico-lean` started
/// as the worker of one card (`splitprove::is_card_worker`). A `prove-leaf` run by hand is
/// nobody's child: it does not call this, and outlives the shell that started it.
///
/// Returns whether this process was handed the id of the process that started it and that
/// process is its parent now, and will not cease to be without this process being ended.
/// Only then may it take that process's word for anything (`exclusive::for_worker`). Never
/// where no comparison is made.
pub fn end_with_parent() -> bool {
    #[cfg(target_os = "linux")]
    {
        // SAFETY: a call of the C library on this process's own state, with constant arguments.
        unsafe {
            libc::prctl(libc::PR_SET_PDEATHSIG, libc::SIGKILL);
        }
        let handed = std::env::var(PARENT_VAR)
            .ok()
            .and_then(|id| id.parse().ok());
        // First thing in the child: no other thread of it reads the environment yet.
        std::env::remove_var(PARENT_VAR);
        if parent_is_gone(handed, std::os::unix::process::parent_id()) {
            // Nobody is left to read a message, and nothing of this process is worth unwinding.
            // SAFETY: ends this process; the C library call takes a constant.
            unsafe { libc::_exit(EXIT_PARENT_GONE) }
        }
        handed.is_some()
    }
    #[cfg(not(target_os = "linux"))]
    false
}

/// For whoever waited for a child: an error if the child ended with [`EXIT_PARENT_GONE`].
/// Such a child did none of its work, so its end says nothing of the proof: the error names a
/// failure of the tool, and is never the refusal of a check. `what` names the child's work.
///
/// Its kind is [`Kind::Other`], set here so that no caller gives it the kind of a refused
/// proof: there is nothing in the proof to change, and the guide's line is all that follows.
pub fn not_a_verdict(status: ExitStatus, what: &str) -> Result<()> {
    did_not_run(status, what, "Nothing was proved")
}

/// [`not_a_verdict`] for a child whose work is one part of several, as the worker of one
/// card is: `undone` says what its end leaves undone.
pub fn did_not_run(status: ExitStatus, what: &str, undone: &str) -> Result<()> {
    if status.code() == Some(EXIT_PARENT_GONE) {
        return Err(Kind::Other.of(anyhow!(
            "{what} did not run: its process did not find the pico-lean that started it as \
             its parent, and ended at once ({status}). That is a failure of the tool, not a \
             verdict on the proof. {undone}"
        )));
    }
    Ok(())
}

/// The child: check, then print the statement the guest would commit, as hex.
pub fn check_in_process(
    export: &Path,
    request: &Path,
    witness: &Path,
    heap_limit: u64,
    checker: Checker,
    progress: Option<&Path>,
) -> Result<()> {
    end_with_parent();
    // Before the heap model starts, so a large input cannot end the child with the heap exit.
    #[cfg(feature = "test-faults")]
    if std::env::var_os(HANG_VAR).is_some() {
        eprintln!("{}", String::from_utf8_lossy(&std::fs::read(export)?));
        loop {
            std::thread::park();
        }
    }
    let progress = progress.map(Progress::create).transpose()?;
    let mut step_recorder = Lookups::new(0);
    let mut eval_steps = 0u64;
    // The same heap is the line for one declaration alone: a check that moves the model's
    // pointer by more than it ends the child with its own exit code (`heapsim`). Only where
    // the checks are told to an observer, below.
    heapsim::start_with(heap_limit, heap_limit);
    // When type checking started: what loading took, for the estimate.
    let mut ready = heapsim::Mark::default();
    let export = std::fs::read(export)?;
    let request = stmt::decode_request(&std::fs::read(request)?)?;
    let witness = stmt::decode_witness(&std::fs::read(witness)?)?;
    let statement = match checker {
        // The single run as `prove` prechecks it: the guest's check in steps, told to an
        // observer that only reads the model's counters and notes which declaration is in
        // check, so that a refusal can name it.
        Checker::Nanoda => step_recorder.record(|| {
            let res =
                stmt::check_export_binary_observed(&request, &export, &witness, &mut |event| {
                    if event == CheckEvent::Ready {
                        ready = heapsim::mark();
                        Lookups::take_with_steps(|_, _| {});
                    }
                    if let Some(progress) = &progress {
                        progress.follow(event);
                    }
                    // After the note of which declaration is in check, so that a stop names it.
                    match event {
                        CheckEvent::Before(_) => heapsim::enter_check(),
                        CheckEvent::After(_) => heapsim::leave_check(),
                        CheckEvent::Loaded | CheckEvent::Ready => {}
                    }
                });
            Lookups::take_with_steps(|_, steps| eval_steps = steps);
            res
        })?,
        Checker::Both => checker.check(&request, &export, &witness)?,
    };
    eprintln!("precheck passed");
    // Stop the model before the output below allocates.
    let stats = heapsim::stop();
    println!("{}", hex::encode(statement.encode()));
    println!(
        "{}",
        Estimate::of_with_steps(stats, ready, eval_steps).line()
    );
    Ok(())
}

/// Whether the check accepts the proof when a checked theorem stays a theorem: the statement
/// crate's `passes_without_sealing`, in a child like every check (the checker's refusal is a
/// panic, and its message can name private declarations: it goes to `log`).
pub fn passes_unsealed(
    export: &Path,
    request: &Path,
    witness: &Path,
    log: &Path,
    limit: Duration,
) -> bool {
    let run = || -> Result<bool> {
        let mut child = child_of_this_process(&std::env::current_exe()?);
        child
            .arg("__unsealed")
            .args([export, request, witness])
            .stdin(Stdio::null())
            .stderr(std::fs::File::create(log)?);
        Ok(output_within(&mut child, limit)?.is_some_and(|(status, _)| status.success()))
    };
    run().unwrap_or(false)
}

/// The child of [`passes_unsealed`]: success exactly when the unsealed check accepts.
pub fn unsealed_in_process(export: &Path, request: &Path, witness: &Path) -> Result<()> {
    end_with_parent();
    let export = std::fs::read(export)?;
    let request = stmt::decode_request(&std::fs::read(request)?)?;
    let witness = stmt::decode_witness(&std::fs::read(witness)?)?;
    ensure!(
        stmt::passes_without_sealing(&request, &export, &witness),
        "the check refuses the proof without sealing as well"
    );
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

    /// The cases of [`end_with_parent`]: a child ends for its parent only when the process
    /// that started it is no longer its parent. `tests/child_parent.rs` runs the child itself.
    #[test]
    fn a_child_tells_a_parent_that_is_gone_by_the_id_it_was_handed() {
        // The parent is alive: it is the one that handed its id over, whatever the id.
        assert!(!parent_is_gone(Some(4321), 4321));
        // Process 1 started the child, as in a container whose entry point is pico-lean.
        // Process 1 for a parent says nothing by itself.
        assert!(!parent_is_gone(Some(1), 1));
        // The parent ended before the child asked: the child was handed on to process 1, or
        // to a subreaper, whose id is neither 1 nor the parent's.
        assert!(parent_is_gone(Some(4321), 1));
        assert!(parent_is_gone(Some(4321), 77));
        // A child of a child is handed its own parent's id, not the id of the first of them.
        assert!(!parent_is_gone(Some(4322), 4322));
        assert!(parent_is_gone(Some(4321), 4322));
        // No id was handed over: nothing to tell by, whoever the parent is.
        assert!(!parent_is_gone(None, 1));
        assert!(!parent_is_gone(None, 4321));
    }

    #[test]
    fn a_child_is_handed_the_id_its_own_parent_has_for_it() {
        // A shell in the place of the child: the id in its environment is the id of its
        // parent as the system gives it, and both are this process's.
        let mut child = child_of_this_process(Path::new("sh"));
        child.args(["-c", &format!("echo ${PARENT_VAR} $PPID")]);
        let (status, out) = output_within(&mut child, Duration::from_secs(60))
            .unwrap()
            .unwrap();
        assert!(status.success());
        let this = std::process::id();
        assert_eq!(
            String::from_utf8_lossy(&out).trim(),
            format!("{this} {this}")
        );
    }

    #[test]
    fn the_end_of_a_child_without_its_parent_is_no_verdict_on_the_proof() {
        let ended_with = |code: i32| {
            let limit = Duration::from_secs(60);
            let ended = output_within(&mut sh(&format!("exit {code}")), limit);
            ended.unwrap().unwrap().0
        };
        let e = not_a_verdict(ended_with(EXIT_PARENT_GONE), "the native precheck").unwrap_err();
        // Not a refusal of the proof, whatever a caller makes of the error later: only the
        // guide's line follows it.
        let e = Kind::CheckerRule.of(e);
        assert_eq!(crate::advice::kind_of(&e), Kind::Other);
        assert_eq!(crate::advice::lines(&e).len(), 1);
        let e = e.to_string();
        assert!(e.starts_with("the native precheck did not run: "), "{e}");
        assert!(e.contains("a failure of the tool, not a verdict"), "{e}");
        assert!(!e.contains("rejected"), "{e}");
        // Every other end is the caller's to read: success, a refusal by the checker (1, or
        // 101 for a panic), and the two exits of the heap model.
        let others = [
            0,
            1,
            101,
            heapsim::EXIT_OUT_OF_HEAP,
            heapsim::EXIT_ONE_DECLARATION_OVER_HEAP,
        ];
        for code in others {
            assert_ne!(code, EXIT_PARENT_GONE);
            not_a_verdict(ended_with(code), "the native precheck").unwrap();
            did_not_run(ended_with(code), "the worker", "Its leaves are not proved").unwrap();
        }
        // The same end of a child whose work was one part of several, in the words of its
        // caller for what is left undone.
        let e = did_not_run(
            ended_with(EXIT_PARENT_GONE),
            "the `prove-leaf` on device `1`",
            "It proved none of the leaves it was given ([2, 5])",
        )
        .unwrap_err();
        assert_eq!(crate::advice::kind_of(&e), Kind::Other);
        let e = e.to_string();
        assert!(
            e.starts_with("the `prove-leaf` on device `1` did not run: "),
            "{e}"
        );
        assert!(
            e.ends_with("It proved none of the leaves it was given ([2, 5])"),
            "{e}"
        );
        assert!(!e.contains("Nothing was proved"), "{e}");
    }
}
