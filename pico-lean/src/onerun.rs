//! The exact count of the global rows of a proof made in one run.
//!
//! One proof holds a limited number of global rows ([`crate::rows::LIMIT`]), and the precheck
//! only estimates a run's count, as a band. Where the band does not tell whether one run holds
//! a proof, the single-run guest is run once in the emulator, which counts them exactly: what a
//! leaf of a proof made in several parts is given before it is proved (`leaf::Emulated`), for
//! the single-run program. The count is kept with what it was taken on, and a proof is made on
//! it only while it is the count of what is proved.

use std::{
    io::{Read, Write},
    num::NonZeroUsize,
    path::Path,
    process::{Command, Stdio},
};

use anyhow::{anyhow, ensure, Context, Result};
use pico_vm::emulator::riscv::record::{get_prover_hardware_config, GpuMemoryTier};
use sha2::{Digest, Sha256};

use crate::{
    checker::Checker,
    leaf::{self, Counted},
    precheck,
};

/// The file of `private/` the count of a single run is kept in: one line, `cycles=<n>
/// chunks=<n> rows=<n> gpu_mem=<24|32> chunk_log2=<n> input=<hex> program=<hex>`. A leaf's
/// count (`leaf::COUNT`) with the single-run program in the place of the leaf program: `input`
/// is the SHA-256 of the run's input vectors, each behind its length, and `program` that of the
/// guest's ELF.
pub const COUNT: &str = "emulated.txt";

/// What the guest prints in the emulator, and one line per record of the run. Private.
pub const LOG: &str = "emulate.log";

/// What a count is of. A run is counted on one input, with one program, at one chunk size and
/// for one memory tier of the cards that prove it; its count says nothing of any other run.
#[derive(Clone, Copy)]
pub struct Run<'a> {
    /// The guest's input vectors in the order of its standard input: the salt, the request, the
    /// export and the witness.
    pub input: &'a [Vec<u8>],
    /// The guest program.
    pub elf: &'a [u8],
    /// log2 of the instructions per chunk.
    pub chunk_log2: u8,
    /// The memory tier of the cards. Pico cuts the records of some precompiles smaller for
    /// cards under 30 GB, and a record's share of the global rows follows its size.
    pub tier: GpuMemoryTier,
}

fn program_digest(elf: &[u8]) -> String {
    hex::encode(Sha256::digest(elf))
}

/// Why a count is not the count of the run that is about to be proved.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NotThisRuns {
    /// There is no count, or none this program reads.
    Unreadable(String),
    /// Taken on another input.
    Input,
    /// Taken with another guest program.
    Program,
    /// Taken at another chunk size.
    ChunkSize,
    /// Taken for cards of another memory tier than those that prove.
    Tier {
        counted: GpuMemoryTier,
        proving: GpuMemoryTier,
    },
}

impl std::fmt::Display for NotThisRuns {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Unreadable(why) => write!(f, "the count of the run's global rows: {why}"),
            Self::Input => write!(
                f,
                "the run's global rows were counted on another input than the one to be proved"
            ),
            Self::Program => write!(
                f,
                "the run's global rows were counted with another guest program than the one to \
                 be proved"
            ),
            Self::ChunkSize => write!(
                f,
                "the run's global rows were counted at another chunk size than the one it is \
                 proved at, and the count depends on it"
            ),
            Self::Tier { counted, proving } => write!(
                f,
                "the run's global rows were counted for cards of the {} GB tier, and this \
                 machine proves at the {} GB tier: the count depends on it",
                leaf::tier_gb(*counted),
                leaf::tier_gb(*proving)
            ),
        }
    }
}

impl std::error::Error for NotThisRuns {}

/// The count kept at `path`, if it is the count of `run`: taken on its input, with its program,
/// at its chunk size and for its memory tier. Whether it is within the limit is the caller's
/// question: a count that is not this run's says nothing about it.
pub fn held(path: &Path, run: &Run) -> Result<Counted, NotThisRuns> {
    let line = std::fs::read_to_string(path)
        .map_err(|e| NotThisRuns::Unreadable(format!("`{}`: {e}", path.display())))?;
    of_run(&line, run)
}

fn of_run(line: &str, run: &Run) -> Result<Counted, NotThisRuns> {
    let counted = Counted::parse(line)
        .ok_or_else(|| NotThisRuns::Unreadable("its line is not a count".into()))?;
    let field = |key: &str| leaf::field(line, key);
    if field("input") != Some(leaf::input_digest(run.input).as_str()) {
        return Err(NotThisRuns::Input);
    }
    if field("program") != Some(program_digest(run.elf).as_str()) {
        return Err(NotThisRuns::Program);
    }
    if field("chunk_log2") != Some(run.chunk_log2.to_string().as_str()) {
        return Err(NotThisRuns::ChunkSize);
    }
    if counted.tier != run.tier {
        return Err(NotThisRuns::Tier {
            counted: counted.tier,
            proving: run.tier,
        });
    }
    Ok(counted)
}

/// A count as it is kept: with everything it was taken on.
fn line_of(counted: &Counted, run: &Run) -> String {
    format!(
        "cycles={} chunks={} rows={} gpu_mem={} chunk_log2={} input={} program={}\n",
        counted.cycles,
        counted.chunks,
        counted.rows,
        leaf::tier_gb(counted.tier),
        run.chunk_log2,
        leaf::input_digest(run.input),
        program_digest(run.elf)
    )
}

/// A run of the single-run guest in the emulator: its count, and the bytes it committed.
pub struct Count {
    pub counted: Counted,
    pub committed: Vec<u8>,
}

/// The single-run guest in Pico's emulator, in a child process as a leaf's guest is: the
/// emulator hands its records on one at a time (`rows::execute`), so the run holds `counters`
/// of them and one more, whatever its length.
pub struct Emulator<'a> {
    /// The `pico-lean` to run as the child.
    pub exe: &'a Path,
    /// The request, the export and the witness of the run as the files of `private/`: the last
    /// three vectors of its input. The first, the salt, is in no file.
    pub files: [&'a Path; 3],
    /// `private/`: where the child's output and the count are kept.
    pub private: &'a Path,
    pub checker: Checker,
    /// The guest given with `--elf`, for a run that is not of an embedded guest.
    pub elf_path: Option<&'a Path>,
    /// Threads that shape the run's records while its emulator goes on.
    pub counters: NonZeroUsize,
}

impl Emulator<'_> {
    /// Run `run` in the emulator, and keep its count in `private/`. Nothing of it is proved.
    pub fn count(&self, run: &Run) -> Result<Count> {
        ensure!(run.input.len() == 4, "a single run's input is four vectors");
        let log = self.private.join(LOG);
        let mut child = Command::new(self.exe);
        child
            .arg("__run-emulate")
            .args(self.files)
            .arg(run.chunk_log2.to_string())
            .arg(self.counters.to_string())
            .arg(self.checker.name());
        if let Some(elf) = self.elf_path {
            child.arg(elf);
        }
        child
            .env("PICO_GPU_MEM", format!("{}gb", leaf::tier_gb(run.tier)))
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(std::fs::File::create(&log)?);
        let mut child = child
            .spawn()
            .context("cannot run the guest in the emulator")?;
        // The salt is written nowhere: the child is handed it on its standard input.
        let mut stdin = child.stdin.take().expect("piped");
        stdin.write_all(&run.input[0])?;
        drop(stdin);
        let output = child.wait_with_output()?;
        ensure!(
            output.status.success(),
            "the guest's run in the emulator failed ({}); details in {} (private)",
            output.status,
            log.display()
        );
        let stdout = String::from_utf8_lossy(&output.stdout);
        let line = stdout.lines().next().unwrap_or("");
        let counted = Counted::parse(line).context("the guest's emulation printed no count")?;
        // The child read the run's files and this process holds its vectors: the count is kept
        // only as the count of what both say it is of.
        let field = |key: &str| leaf::field(line, key);
        ensure!(
            field("input") == Some(leaf::input_digest(run.input).as_str()),
            "the guest was run in the emulator on another input than this run's: a file of {} \
             changed under it",
            self.private.display()
        );
        ensure!(
            field("program") == Some(program_digest(run.elf).as_str()),
            "the guest that was run in the emulator is another program than this run's"
        );
        ensure!(
            counted.tier == run.tier,
            "the guest was emulated for cards of the {} GB tier, not the {} GB tier asked for",
            leaf::tier_gb(counted.tier),
            leaf::tier_gb(run.tier)
        );
        let committed = field("committed")
            .and_then(|bytes| hex::decode(bytes).ok())
            .context("the guest's emulation printed no committed bytes")?;
        std::fs::write(self.private.join(COUNT), line_of(&counted, run))?;
        Ok(Count { counted, committed })
    }
}

/// The child: the single-run guest in the emulator, on the salt read from standard input and
/// the three files. Prints the run's cycles, chunks and exact global row count, what it ran
/// (the digests of its input and of its program), and the bytes the guest committed. What the
/// guest prints, and one line per record of the run, go to stderr, which the parent points at
/// a private log.
pub fn emulate_in_process(
    files: [&Path; 3],
    chunk_log2: u8,
    counters: NonZeroUsize,
    checker: Checker,
    elf: Option<&Path>,
) -> Result<()> {
    precheck::end_with_parent();
    let elf = checker.load_elf(elf)?;
    let mut salt = Vec::new();
    std::io::stdin().read_to_end(&mut salt)?;
    let mut input = vec![salt];
    for file in files {
        input.push(std::fs::read(file).with_context(|| format!("`{}`", file.display()))?);
    }
    let run = crate::rows::execute(&elf, &input, 1 << chunk_log2, counters)
        .map_err(|e| anyhow!("the guest did not accept its input: {e}"))?;
    let rows = run
        .rows
        .map_err(|why| anyhow!("a record of the run has no shape the prover takes: {why}"))?;
    // The tier the run was emulated for: latched by its first record from `PICO_GPU_MEM`, or
    // the 32 GB tier without it.
    let tier = get_prover_hardware_config().tier();
    println!(
        "cycles={} chunks={} rows={rows} gpu_mem={} input={} program={} committed={}",
        run.cycles,
        run.chunks,
        leaf::tier_gb(tier),
        leaf::input_digest(&input),
        program_digest(&elf),
        hex::encode(&run.committed_bytes)
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use GpuMemoryTier::{Tier24GB, Tier32GB};

    fn input() -> Vec<Vec<u8>> {
        vec![
            vec![7; 32],
            b"request".to_vec(),
            b"export".to_vec(),
            b"witness".to_vec(),
        ]
    }

    /// A count is the count of one run: it is refused for another input, another program,
    /// another chunk size and another memory tier, each for its own reason, and whatever the
    /// figure it holds.
    #[test]
    fn a_count_is_held_only_for_the_run_it_was_taken_on() {
        let (input, elf) = (input(), b"the guest".to_vec());
        let run = Run {
            input: &input,
            elf: &elf,
            chunk_log2: 23,
            tier: Tier32GB,
        };
        let counted = Counted {
            cycles: 7_000_000,
            chunks: 2,
            rows: 1500,
            tier: Tier32GB,
        };
        let line = line_of(&counted, &run);
        assert_eq!(of_run(&line, &run), Ok(counted));

        // Another input: one byte of the salt, of a vector, or a byte moved between two.
        let mut salted = input.clone();
        salted[0][0] ^= 1;
        let mut changed = input.clone();
        changed[3].push(0);
        let mut moved = input.clone();
        let byte = moved[1].pop().unwrap();
        moved[2].insert(0, byte);
        for other in [&salted, &changed, &moved] {
            let other = Run {
                input: other,
                ..run
            };
            assert_eq!(of_run(&line, &other), Err(NotThisRuns::Input));
        }
        // Another program.
        let other = Run {
            elf: b"another guest",
            ..run
        };
        assert_eq!(of_run(&line, &other), Err(NotThisRuns::Program));
        // Another chunk size.
        let other = Run {
            chunk_log2: 22,
            ..run
        };
        assert_eq!(of_run(&line, &other), Err(NotThisRuns::ChunkSize));
        // Another tier, in both directions.
        let other = Run {
            tier: Tier24GB,
            ..run
        };
        assert_eq!(
            of_run(&line, &other),
            Err(NotThisRuns::Tier {
                counted: Tier32GB,
                proving: Tier24GB
            })
        );
        let small = line_of(
            &Counted {
                tier: Tier24GB,
                ..counted
            },
            &other,
        );
        assert_eq!(
            of_run(&small, &run),
            Err(NotThisRuns::Tier {
                counted: Tier24GB,
                proving: Tier32GB
            })
        );
        // A leaf's count is not a run's: it names no program of a single run.
        let of_a_leaf = format!(
            "cycles=7 chunks=1 rows=1 gpu_mem=32 chunk_log2=23 input={} leaf={}",
            leaf::input_digest(&input),
            program_digest(&elf)
        );
        assert_eq!(of_run(&of_a_leaf, &run), Err(NotThisRuns::Program));
        // No count, and what is not one.
        for line in ["", "rows=many", "cycles=7 chunks=1"] {
            assert!(matches!(
                of_run(line, &run),
                Err(NotThisRuns::Unreadable(_))
            ));
        }
        let missing = held(Path::new("nowhere/emulated.txt"), &run).unwrap_err();
        assert!(matches!(missing, NotThisRuns::Unreadable(_)), "{missing}");
        // Each reason says what the count was taken on.
        for (reason, said) in [
            (NotThisRuns::Input, "another input"),
            (NotThisRuns::Program, "another guest program"),
            (NotThisRuns::ChunkSize, "another chunk size"),
            (
                NotThisRuns::Tier {
                    counted: Tier32GB,
                    proving: Tier24GB,
                },
                "the 32 GB tier, and this machine proves at the 24 GB tier",
            ),
        ] {
            assert!(reason.to_string().contains(said), "{reason}");
        }
    }

    /// The kept line reads back as the count it was written from.
    #[test]
    fn the_kept_line_names_what_the_count_was_taken_on() {
        let (input, elf) = (input(), b"the guest".to_vec());
        let run = Run {
            input: &input,
            elf: &elf,
            chunk_log2: 22,
            tier: Tier24GB,
        };
        let counted = Counted {
            cycles: 9,
            chunks: 3,
            rows: 42,
            tier: Tier24GB,
        };
        let line = line_of(&counted, &run);
        assert!(
            line.starts_with("cycles=9 chunks=3 rows=42 gpu_mem=24 chunk_log2=22 input="),
            "{line}"
        );
        assert!(line.contains(" program=") && line.ends_with('\n'), "{line}");
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join(COUNT);
        std::fs::write(&path, &line).unwrap();
        assert_eq!(held(&path, &run), Ok(counted));
    }
}
