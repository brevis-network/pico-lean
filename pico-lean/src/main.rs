//! `pico-lean`: prove with Pico that a public Lean 4 theorem has a proof the in-guest kernel
//! checker (nanoda_lib; with `--checker both`, con-ron as well) accepts, and verify such a proof,
//! without the Lean proof leaving the prover's machine. The default COMPRESS proof is not
//! zero-knowledge. See README.md.

mod aggtree;
mod checker;
mod cutter;
mod exclusive;
mod gnark_build;
mod groth16;
mod heapsim;
mod layout;
mod leaf;
mod lean;
mod precheck;
mod pretty;
mod profile;
mod prove;
mod public;
// The whole file of the precheck's estimate and count of the global rows, which is a change of
// its own: what this build does not call yet (the count a proof publishes, the note for a
// refusal) is called where that change lands.
#[allow(dead_code)]
mod rows;
mod safety;
mod split;
mod splitprove;
mod stmt;
mod table;
mod verify;
mod vkey;
mod witness;

use std::{path::PathBuf, process::ExitCode};

use anyhow::Result;
use clap::{Parser, Subcommand};

use crate::checker::Checker;

#[global_allocator]
static ALLOC: heapsim::GuestHeapModel = heapsim::GuestHeapModel;

#[derive(Parser, Debug)]
#[command(
    name = "pico-lean",
    version,
    about = "Prove and verify Lean 4 theorems with Pico (COMPRESS by default, optional Groth16)"
)]
struct Cli {
    #[command(subcommand)]
    cmd: Cmd,
}

/// Which checker the guest runs; prover and verifier must choose the same one.
#[derive(clap::Args, Debug)]
struct CheckerArg {
    /// The guest's checker: `nanoda` (the default guest), or `both`, a second guest program in
    /// which con-ron and nanoda must both accept. Each has its own program id.
    #[arg(long, value_enum, default_value_t, value_name = "CHECKER")]
    checker: Checker,
}

#[derive(Subcommand, Debug)]
enum Cmd {
    /// Check natively, then prove to COMPRESS (default, not zero-knowledge) or Groth16. Writes
    /// <out>/public (hand to the verifier) and <out>/private (never share).
    Prove {
        /// The Lean file holding the proof (inside a lake project).
        #[arg(required_unless_present = "export")]
        file: Option<PathBuf>,
        /// Full name of the theorem, e.g. `Foo.my_add_comm`.
        #[arg(long)]
        theorem: String,
        /// The public challenge file (same statement, proof `sorry`), inside the same project.
        #[arg(long)]
        challenge: PathBuf,
        /// The lake project [default: nearest ancestor of the file with a lakefile].
        #[arg(long)]
        project: Option<PathBuf>,
        #[arg(long, default_value = "pico-lean-out")]
        out: PathBuf,
        /// Prove on the GPU (needs a build with `--features cuda`).
        #[arg(long)]
        gpu: bool,
        /// Guest ELF [default: the one embedded at build time for --checker].
        #[arg(long)]
        elf: Option<PathBuf>,
        #[command(flatten)]
        checker_arg: CheckerArg,
        #[command(flatten)]
        env_args: public::EnvArgs,
        /// Testing: precheck and execute the guest, no proof; writes public/committed.bin.
        #[arg(long)]
        execute_only: bool,
        /// Prove through Pico wrap and run gnark (PICO_GNARK_BIN or PICO_GNARK_IMAGE).
        #[arg(long, requires = "keys", conflicts_with = "execute_only")]
        groth16: bool,
        /// Groth16 setup directory. Supply existing keys or use --setup for local tests.
        #[arg(long, requires = "groth16", value_name = "DIR")]
        keys: Option<PathBuf>,
        /// Generate test-only keys in a new --keys directory. Never use for production.
        #[arg(long, requires = "groth16")]
        setup: bool,
        /// Testing: use this export as the private export instead of building the file.
        #[arg(long, value_name = "NDJSON")]
        export: Option<PathBuf>,
        /// Testing: skip the native precheck and go straight to the guest.
        #[arg(long)]
        skip_precheck: bool,
        /// Stop the native precheck after this many seconds and fail, proving nothing.
        #[arg(long, value_name = "SECONDS", default_value = "1800")]
        precheck_timeout: std::num::NonZeroU64,
        /// Run the guest even when the precheck estimates it would run out of heap.
        #[arg(long)]
        ignore_heap_estimate: bool,
        /// Check, and prove, in several parts, to one proof: `auto` when one run would not fit,
        /// `never` (one run or nothing), or `always` (testing). With --execute-only the parts
        /// are checked natively and stored, for `prove-leaf` and `aggregate`.
        #[arg(long, value_enum, value_name = "WHEN", conflicts_with = "checker")]
        split: Option<prove::SplitMode>,
        /// A cap on the predicted guest cycles of one part [default: none: a part is filled
        /// toward Pico's limit of global rows].
        #[arg(long, value_name = "CYCLES")]
        split_cycles: Option<std::num::NonZeroU64>,
        /// Budget of guest heap per part, in MiB [default: 85% of the guest's heap].
        #[arg(long, value_name = "MIB")]
        split_heap_mib: Option<std::num::NonZeroU64>,
        /// Testing (`test-faults` builds only): corrupt the guest input, `<kind>:<arg>`.
        #[arg(long = "fault", value_name = "KIND:ARG", hide = !cfg!(feature = "test-faults"))]
        faults: Vec<String>,
        /// Chunk proofs in flight at once; lower means less peak memory
        /// [default: PROVE_CONCURRENCY, else the most, up to 4, that fit in RAM; see the README].
        #[arg(long, value_name = "N")]
        concurrency: Option<std::num::NonZeroUsize>,
        /// Prover worker threads [default: RAYON_NUM_THREADS, else all cores].
        #[arg(long, value_name = "N")]
        threads: Option<std::num::NonZeroUsize>,
        /// Emulation replay workers [default: 2 below 32 GB RAM, else Pico's].
        #[arg(long, value_name = "N")]
        emulation_workers: Option<std::num::NonZeroUsize>,
        /// Instructions per chunk, as a power of two: 23 or 22 (less memory, more chunks); the
        /// program id is the same for both [default: from RAM, see the README].
        #[arg(long, value_name = "N", value_parser = clap::value_parser!(u8).range(22..=23))]
        chunk_size_log2: Option<u8>,
    },
    /// Prove leaves of a proof made in several parts, from the inputs a `prove --split` run
    /// stored in <OUT>. A leaf that already has its proof is skipped: run it again after a stop.
    ProveLeaf {
        /// The --out directory of the `prove --split` run.
        out: PathBuf,
        /// The leaf to prove, counted from 1 as the plan prints them (repeatable)
        /// [default: every leaf].
        #[arg(long = "leaf", value_name = "N")]
        leaves: Vec<std::num::NonZeroUsize>,
        /// Run the leaves in the emulator, no proof: counts each run's global rows exactly and
        /// keeps the count with the leaf, where proving reads it.
        #[arg(long, conflicts_with = "uncounted")]
        execute_only: bool,
        /// Prove a leaf whose global rows were not counted in the emulator. A run over the
        /// limit of one proof then fails only at its end.
        #[arg(long)]
        uncounted: bool,
        #[command(flatten)]
        how: HowToProve,
    },
    /// Make the proof of a proof made in several parts from the leaf proofs stored in <OUT>:
    /// proves the aggregator over them and writes <OUT>/public.
    Aggregate {
        /// The --out directory of the `prove --split` run.
        out: PathBuf,
        #[command(flatten)]
        how: HowToAggregate,
    },
    /// Verify a proof directory against your own Challenge.lean and the expected vkey.
    Verify {
        public_dir: PathBuf,
        #[arg(long)]
        challenge: PathBuf,
        /// The theorem you expect, e.g. `Foo.my_add_comm` (required: the prover must not pick it).
        #[arg(long)]
        theorem: String,
        #[arg(long)]
        project: Option<PathBuf>,
        /// Expected guest program id, from a trusted `pico-lean vkey` or the README. Repeatable:
        /// the proof must name one of the ids given (the single-run guest's, and the
        /// aggregator's for a proof made in several parts).
        #[arg(long = "vkey", required = true, value_name = "VKEY")]
        vkeys: Vec<String>,
        /// Require a Groth16 proof. Never fall back to COMPRESS.
        #[arg(long, requires = "groth16_vk")]
        groth16: bool,
        /// Trusted Groth16 verifying key obtained independently of the proof directory.
        #[arg(long, requires = "groth16", value_name = "FILE")]
        groth16_vk: Option<PathBuf>,
        #[command(flatten)]
        checker_arg: CheckerArg,
        #[command(flatten)]
        env_args: public::EnvArgs,
    },
    /// Print the PublicStatement a correct proof of the theorem commits.
    Statement {
        challenge: PathBuf,
        #[arg(long)]
        theorem: String,
        #[arg(long)]
        project: Option<PathBuf>,
        #[command(flatten)]
        checker_arg: CheckerArg,
        /// The statement a proof made in several parts (`prove --split`) commits: the same,
        /// under the split checker's identity.
        #[arg(long, conflicts_with = "checker")]
        split: bool,
        #[command(flatten)]
        env_args: public::EnvArgs,
    },
    /// Print the public environment root: the closure of the Challenge's imports (plus any
    /// --public-module).
    EnvRoot {
        challenge: PathBuf,
        #[arg(long)]
        project: Option<PathBuf>,
        #[command(flatten)]
        env_args: public::EnvArgs,
    },
    /// Print the guest program id (vkey) verifiers pin: the whitelist-mode `vm_vk` digest of the ELF.
    Vkey {
        /// An ELF to print the id of, instead of the embedded program `--checker` or `--program`
        /// selects.
        #[arg(long, conflicts_with_all = ["checker", "program"])]
        elf: Option<PathBuf>,
        #[command(flatten)]
        checker_arg: CheckerArg,
        /// Which embedded program: the single-run guest of `--checker`, or the leaf or the
        /// aggregator of a proof made in several parts, which exist for the default checker only.
        #[arg(long, value_enum, default_value = "single", conflicts_with = "checker")]
        program: vkey::Program,
    },
    /// Decode a committed.bin into PublicStatement JSON.
    Decode { committed: PathBuf },
    #[command(name = "__precheck", hide = true)]
    Precheck {
        export: PathBuf,
        request: PathBuf,
        witness: PathBuf,
        /// The guest's heap in bytes; 0 for no limit.
        heap_limit: u64,
        #[arg(value_enum)]
        checker: Checker,
        /// Where to keep the index of the declaration in check.
        progress: Option<PathBuf>,
    },
    #[command(name = "__unsealed", hide = true)]
    Unsealed {
        export: PathBuf,
        request: PathBuf,
        witness: PathBuf,
    },
    #[command(name = "__profile", hide = true)]
    Profile {
        export: PathBuf,
        request: PathBuf,
        witness: PathBuf,
        out: PathBuf,
    },
    #[command(name = "__leaf-precheck", hide = true)]
    LeafPrecheck {
        dir: PathBuf,
        /// The leaf guest's heap in bytes; 0 for no limit.
        heap_limit: u64,
    },
    #[command(name = "__leaf-emulate", hide = true)]
    LeafEmulate {
        dir: PathBuf,
        chunk_log2: u8,
        counters: std::num::NonZeroUsize,
    },
}

/// How `prove-leaf` and `aggregate` prove: the settings of `prove`.
#[derive(clap::Args, Debug)]
struct HowToProve {
    /// Prove on the GPU (needs a build with `--features cuda`).
    #[arg(long)]
    gpu: bool,
    /// Chunk proofs in flight at once; lower means less peak memory
    /// [default: PROVE_CONCURRENCY, else the most, up to 4, that fit in RAM].
    #[arg(long, value_name = "N")]
    concurrency: Option<std::num::NonZeroUsize>,
    /// Prover worker threads [default: RAYON_NUM_THREADS, else all cores].
    #[arg(long, value_name = "N")]
    threads: Option<std::num::NonZeroUsize>,
    /// Emulation replay workers [default: 2 below 32 GB RAM, else Pico's].
    #[arg(long, value_name = "N")]
    emulation_workers: Option<std::num::NonZeroUsize>,
    /// Instructions per chunk, as a power of two: 23 or 22 [default: the size the split was
    /// planned at, which is the size its leaves were counted at].
    #[arg(long, value_name = "N", value_parser = clap::value_parser!(u8).range(22..=23))]
    chunk_size_log2: Option<u8>,
    /// Testing (`test-faults` builds only): give the aggregator other leaf proofs than it
    /// claims, or leave out host-side checks, `<kind>:<arg>`.
    #[arg(long = "fault", value_name = "KIND:ARG", hide = !cfg!(feature = "test-faults"))]
    faults: Vec<String>,
}

impl HowToProve {
    fn stored(self, out: PathBuf) -> prove::StoredArgs {
        prove::StoredArgs {
            out,
            gpu: self.gpu,
            concurrency: self.concurrency,
            threads: self.threads,
            emulation_workers: self.emulation_workers,
            chunk_size_log2: self.chunk_size_log2,
            faults: self.faults,
        }
    }
}

/// How `aggregate` proves: the settings of `prove-leaf` that do something for it. There is no
/// `--gpu`, because the aggregator is proved by a build without `cuda`, and no
/// `--emulation-workers`, because its guest runs for a moment on one thread.
#[derive(clap::Args, Debug)]
struct HowToAggregate {
    /// Recursion proofs in flight at once; lower means less peak memory
    /// [default: PROVE_CONCURRENCY, else the most, up to 4, that fit in RAM].
    #[arg(long, value_name = "N")]
    concurrency: Option<std::num::NonZeroUsize>,
    /// Prover worker threads [default: RAYON_NUM_THREADS, else all cores].
    #[arg(long, value_name = "N")]
    threads: Option<std::num::NonZeroUsize>,
    /// Instructions per chunk, as a power of two: 23 or 22. The aggregator's run is one chunk
    /// at either.
    #[arg(long, value_name = "N", value_parser = clap::value_parser!(u8).range(22..=23))]
    chunk_size_log2: Option<u8>,
    /// Testing (`test-faults` builds only): give the aggregator other leaf proofs than it
    /// claims, or leave out host-side checks, `<kind>:<arg>`.
    #[arg(long = "fault", value_name = "KIND:ARG", hide = !cfg!(feature = "test-faults"))]
    faults: Vec<String>,
}

impl HowToAggregate {
    fn stored(self, out: PathBuf) -> prove::StoredArgs {
        prove::StoredArgs {
            out,
            gpu: false,
            concurrency: self.concurrency,
            threads: self.threads,
            emulation_workers: None,
            chunk_size_log2: self.chunk_size_log2,
            faults: self.faults,
        }
    }
}

fn main() -> ExitCode {
    let cli = Cli::parse();
    safety::raise_open_file_limit();
    run(cli.cmd)
}

/// Runs a command and maps the outcome to the process exit code: `verify` has its own codes
/// (see [`verify::Failure`]), every other failure is 1.
fn run(cmd: Cmd) -> ExitCode {
    // One pico-lean at a time works on an output directory: held until the command ends.
    let lock = match &cmd {
        Cmd::Prove { out, .. } => exclusive::for_command(out, false, true),
        Cmd::Aggregate { out, .. } => exclusive::for_command(out, false, false),
        Cmd::ProveLeaf { out, .. } => exclusive::for_command(out, true, false),
        _ => Ok(None),
    };
    let _lock = match lock {
        Ok(lock) => lock,
        Err(e) => return failure(e),
    };
    let r = match cmd {
        Cmd::Verify {
            public_dir,
            challenge,
            theorem,
            project,
            vkeys,
            groth16: _,
            groth16_vk,
            checker_arg,
            env_args,
        } => {
            return verify_cmd(verify::VerifyArgs {
                public_dir,
                challenge,
                project,
                vkeys,
                groth16_vk,
                theorem,
                checker: checker_arg.checker,
                env_args,
            });
        }
        Cmd::Prove {
            file,
            theorem,
            challenge,
            project,
            out,
            gpu,
            elf,
            checker_arg,
            env_args,
            execute_only,
            groth16: _,
            keys,
            setup,
            export,
            skip_precheck,
            precheck_timeout,
            ignore_heap_estimate,
            split,
            split_cycles,
            split_heap_mib,
            faults,
            concurrency,
            threads,
            emulation_workers,
            chunk_size_log2,
        } => prove::run(prove::ProveArgs {
            concurrency,
            threads,
            emulation_workers,
            chunk_size_log2,
            file,
            theorem,
            challenge,
            project,
            out,
            gpu,
            elf,
            checker: checker_arg.checker,
            env_args,
            execute_only,
            groth16: keys.map(|keys| groth16::Options { keys, setup }),
            export,
            skip_precheck,
            precheck_timeout,
            ignore_heap_estimate,
            split,
            split_cycles,
            split_heap_mib,
            faults,
        }),
        Cmd::ProveLeaf {
            out,
            leaves,
            execute_only,
            uncounted,
            how,
        } => prove::prove_leaves_cmd(how.stored(out), &leaves, execute_only, uncounted),
        Cmd::Aggregate { out, how } => prove::aggregate_cmd(how.stored(out)),
        Cmd::Statement {
            challenge,
            theorem,
            project,
            checker_arg,
            split,
            env_args,
        } => (|| {
            let e = public::expectation(
                &challenge,
                project.as_deref(),
                &theorem,
                &env_args,
                checker_arg.checker,
            )?;
            let statement = if split {
                e.statement.with_split_checker()
            } else {
                e.statement
            };
            print_statement(&statement)
        })(),
        Cmd::EnvRoot {
            challenge,
            project,
            env_args,
        } => (|| {
            let project = lean::find_project(&challenge, project.as_deref())?;
            let tc = lean::Toolchain::locate(&project)?;
            let env = public::public_env(&project, &tc, &challenge, &env_args)?;
            println!("{}", stmt::hex32(&env.root));
            eprintln!(
                "{} root module(s), {} leaves; axiom whitelist: {}",
                env.modules.len(),
                env.leaf_count(),
                env.axiom_whitelist
                    .iter()
                    .map(|a| a.name.as_str())
                    .collect::<Vec<_>>()
                    .join(", ")
            );
            Ok(())
        })(),
        Cmd::Vkey {
            elf,
            checker_arg,
            program,
        } => (|| {
            let given = elf.is_some();
            let elf = match program {
                vkey::Program::Single => checker_arg.checker.load_elf(elf.as_deref())?,
                other => other.embedded_elf()?.to_vec(),
            };
            let vkey = vkey::vkey_of_elf(&elf)?;
            println!("{vkey}");
            eprintln!("(BN254 form: {})", vkey::vkey_hash_bn254(&vkey)?);
            if given {
                // Both guests build to the same file name, so say which one this is.
                match Checker::of_elf(&elf) {
                    Some(c) => eprintln!("(this build's `--checker {}` guest)", c.name()),
                    None => eprintln!("(not a guest embedded in this build)"),
                }
            }
            Ok(())
        })(),
        Cmd::Decode { committed } => (|| {
            let b = std::fs::read(&committed)?;
            print_statement(&stmt::PublicStatement::decode(&b)?)
        })(),
        Cmd::Precheck {
            export,
            request,
            witness,
            heap_limit,
            checker,
            progress,
        } => precheck::check_in_process(
            &export,
            &request,
            &witness,
            heap_limit,
            checker,
            progress.as_deref(),
        ),
        Cmd::Unsealed {
            export,
            request,
            witness,
        } => precheck::unsealed_in_process(&export, &request, &witness),
        Cmd::Profile {
            export,
            request,
            witness,
            out,
        } => profile::profile_in_process(&export, &request, &witness, &out),
        Cmd::LeafPrecheck { dir, heap_limit } => leaf::check_in_process(&dir, heap_limit),
        Cmd::LeafEmulate {
            dir,
            chunk_log2,
            counters,
        } => leaf::emulate_in_process(&dir, chunk_log2, counters),
    };
    match r {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => failure(e),
    }
}

fn failure(e: anyhow::Error) -> ExitCode {
    eprintln!("error: {e:#}");
    ExitCode::FAILURE
}

fn print_statement(s: &stmt::PublicStatement) -> Result<()> {
    println!(
        "{}",
        serde_json::to_string_pretty(&vkey::statement_json(s, None))?
    );
    Ok(())
}

fn verify_cmd(args: verify::VerifyArgs) -> ExitCode {
    let checker = args.checker;
    match verify::run(args) {
        Ok(v) => {
            println!("theorem {} : {}", v.statement.target, v.target_type);
            print_statement(&v.statement).unwrap();
            println!("program id of the proof: {}", v.vkey);
            println!(
                "VERIFIED: `{}` has a proof accepted by {}",
                v.statement.target,
                checker.accepted_by()
            );
            ExitCode::SUCCESS
        }
        Err(f) => {
            eprintln!("{f}");
            ExitCode::from(f.exit_code())
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parse(args: &[&str]) -> Result<Cli, clap::Error> {
        Cli::try_parse_from(std::iter::once("pico-lean").chain(args.iter().copied()))
    }

    const ID: &str = "0x0101010101010101010101010101010101010101010101010101010101010101";

    #[test]
    fn prove_args() {
        let base = [
            "prove",
            "MyProof.lean",
            "--theorem",
            "Foo.t",
            "--challenge",
            "Challenge.lean",
        ];
        let c = parse(&base).unwrap();
        match c.cmd {
            Cmd::Prove {
                file,
                out,
                gpu,
                execute_only,
                precheck_timeout,
                ..
            } => {
                assert_eq!(file.unwrap(), PathBuf::from("MyProof.lean"));
                assert_eq!(out, PathBuf::from("pico-lean-out"));
                assert!(!gpu && !execute_only);
                assert_eq!(precheck_timeout.get(), 1800);
            }
            other => panic!("{other:?}"),
        }
        let c = parse(&[&base[..], &["--concurrency", "1"]].concat()).unwrap();
        let Cmd::Prove { concurrency, .. } = &c.cmd else {
            panic!()
        };
        assert_eq!(concurrency.map(|n| n.get()), Some(1));
        assert!(parse(&[&base[..], &["--concurrency", "0"]].concat()).is_err());
        // Only the two chunk sizes the whitelist ladder fits.
        for (k, ok) in [("21", false), ("22", true), ("23", true), ("24", false)] {
            let args = [&base[..], &["--chunk-size-log2", k]].concat();
            assert_eq!(parse(&args).is_ok(), ok, "--chunk-size-log2 {k}");
        }
        // The file may be replaced by --export, but one of them is required.
        assert!(parse(&["prove", "--theorem", "T", "--challenge", "C.lean"]).is_err());
        parse(&[
            "prove",
            "--theorem",
            "T",
            "--challenge",
            "C.lean",
            "--export",
            "e.ndjson",
        ])
        .unwrap();
        // --theorem and --challenge are required.
        assert!(parse(&["prove", "MyProof.lean", "--challenge", "C.lean"]).is_err());
        assert!(parse(&["prove", "MyProof.lean", "--theorem", "T"]).is_err());
    }

    #[test]
    fn split_flags() {
        let base = ["prove", "P.lean", "--theorem", "T", "--challenge", "C.lean"];
        type Flags = (Option<prove::SplitMode>, Option<u64>, Option<u64>);
        let split = |opts: &[&str]| -> Result<Flags, clap::Error> {
            match parse(&[&base[..], opts].concat())?.cmd {
                Cmd::Prove {
                    split,
                    split_cycles,
                    split_heap_mib,
                    ..
                } => Ok((
                    split,
                    split_cycles.map(|n| n.get()),
                    split_heap_mib.map(|n| n.get()),
                )),
                other => panic!("{other:?}"),
            }
        };
        use prove::SplitMode::{Always, Auto, Never};
        assert_eq!(split(&[]).unwrap(), (None, None, None));
        assert_eq!(split(&["--split", "never"]).unwrap().0, Some(Never));
        assert_eq!(split(&["--split", "always"]).unwrap().0, Some(Always));
        assert_eq!(split(&["--split", "auto"]).unwrap().0, Some(Auto));
        assert!(split(&["--split", "sometimes"]).is_err());
        assert!(split(&["--split", "auto", "--checker", "both"]).is_err());
        // `statement --split` prints what such a proof commits; it is the default checker's.
        let statement =
            |opts: &[&str]| parse(&[&["statement", "C.lean", "--theorem", "T"][..], opts].concat());
        assert!(matches!(
            statement(&["--split"]).unwrap().cmd,
            Cmd::Statement { split: true, .. }
        ));
        assert!(statement(&["--split", "--checker", "both"]).is_err());
        assert_eq!(
            split(&["--split-cycles", "20000000", "--split-heap-mib", "512"]).unwrap(),
            (None, Some(20_000_000), Some(512))
        );
        assert!(split(&["--split-cycles", "0"]).is_err());
        assert!(split(&["--split-heap-mib", "0"]).is_err());
    }

    #[test]
    fn no_command_takes_a_verifier_challenge() {
        let commands: [&[&str]; 3] = [
            &["prove", "P.lean", "--theorem", "T", "--challenge", "C.lean"],
            &[
                "verify",
                "public",
                "--theorem",
                "T",
                "--challenge",
                "C.lean",
                "--vkey",
                ID,
            ],
            &["statement", "C.lean", "--theorem", "T"],
        ];
        for base in commands {
            parse(base).unwrap();
            assert!(parse(&[base, &["--verifier-challenge", ID]].concat()).is_err());
            assert!(parse(&[base, &["--no-verifier-challenge"]].concat()).is_err());
        }
    }

    /// `--checker` defaults to the default guest everywhere, and takes only the two names.
    #[test]
    fn the_checker_is_nanoda_unless_asked() {
        let prove = ["prove", "P.lean", "--theorem", "T", "--challenge", "C.lean"];
        let checker_of = |extra: &[&str]| match parse(&[&prove[..], extra].concat()).unwrap().cmd {
            Cmd::Prove { checker_arg, .. } => checker_arg.checker,
            other => panic!("{other:?}"),
        };
        assert_eq!(checker_of(&[]), Checker::Nanoda);
        assert_eq!(checker_of(&["--checker", "nanoda"]), Checker::Nanoda);
        assert_eq!(checker_of(&["--checker", "both"]), Checker::Both);
        assert!(parse(&[&prove[..], &["--checker", "con-ron"]].concat()).is_err());

        let verify = [
            "verify",
            "out/public",
            "--theorem",
            "T",
            "--challenge",
            "C.lean",
            "--vkey",
            "00",
        ];
        for (args, expected) in [
            (vec![], Checker::Nanoda),
            (vec!["--checker", "both"], Checker::Both),
        ] {
            match parse(&[&verify[..], &args[..]].concat()).unwrap().cmd {
                Cmd::Verify { checker_arg, .. } => assert_eq!(checker_arg.checker, expected),
                other => panic!("{other:?}"),
            }
        }
        match parse(&["vkey", "--checker", "both"]).unwrap().cmd {
            Cmd::Vkey { checker_arg, .. } => assert_eq!(checker_arg.checker, Checker::Both),
            other => panic!("{other:?}"),
        }
        // `vkey` prints the id of one program: an ELF, or an embedded guest, not both.
        assert!(parse(&["vkey", "--elf", "guest.elf"]).is_ok());
        assert!(parse(&["vkey", "--elf", "guest.elf", "--checker", "both"]).is_err());
        assert!(parse(&["vkey", "--elf", "guest.elf", "--checker", "nanoda"]).is_err());
        match parse(&["statement", "C.lean", "--theorem", "T", "--checker", "both"])
            .unwrap()
            .cmd
        {
            Cmd::Statement { checker_arg, .. } => assert_eq!(checker_arg.checker, Checker::Both),
            other => panic!("{other:?}"),
        }
    }

    #[test]
    fn groth16_is_explicit_on_both_sides() {
        let prove = |opts: &[&str]| {
            parse(
                &[
                    &["prove", "P.lean", "--theorem", "T", "--challenge", "C.lean"][..],
                    opts,
                ]
                .concat(),
            )
        };
        assert!(prove(&["--groth16", "--keys", "test", "--setup"]).is_ok());
        assert!(prove(&["--groth16", "--keys", "existing"]).is_ok());
        assert!(prove(&["--groth16"]).is_err());
        assert!(prove(&["--keys", "test"]).is_err());
        assert!(prove(&["--setup"]).is_err());
        assert!(prove(&["--groth16", "--keys", "test", "--execute-only"]).is_err());
        let verify = |opts: &[&str]| {
            parse(
                &[
                    &[
                        "verify",
                        "public",
                        "--theorem",
                        "T",
                        "--challenge",
                        "C.lean",
                        "--vkey",
                        ID,
                    ][..],
                    opts,
                ]
                .concat(),
            )
        };
        assert!(verify(&["--groth16", "--groth16-vk", "trusted/vk"]).is_ok());
        assert!(verify(&["--groth16"]).is_err());
        assert!(verify(&["--groth16-vk", "trusted/vk"]).is_err());
    }

    #[test]
    fn verify_needs_vkey_challenge_file_and_theorem() {
        let ok = [
            "verify",
            "out/public",
            "--challenge",
            "C.lean",
            "--theorem",
            "Foo.t",
            "--vkey",
            "0x00",
        ];
        parse(&ok).unwrap();
        // --vkey can be given more than once: the proof must name one of the ids.
        let c = parse(&[&ok[..], &["--vkey", "0x01"]].concat()).unwrap();
        let Cmd::Verify { vkeys, .. } = &c.cmd else {
            panic!()
        };
        assert_eq!(vkeys, &["0x00", "0x01"]);
        // Each of --theorem, --vkey and --challenge is required.
        for missing in ["--theorem", "--vkey", "--challenge"] {
            let at = ok.iter().position(|a| *a == missing).unwrap();
            let mut args = ok.to_vec();
            args.drain(at..at + 2);
            assert!(parse(&args).is_err(), "verify without {missing}");
        }
    }

    #[test]
    fn other_subcommands() {
        parse(&["statement", "C.lean", "--theorem", "T"]).unwrap();
        assert!(parse(&["env-root"]).is_err());
        parse(&["env-root", "C.lean", "--project", "p"]).unwrap();
        let c = parse(&[
            "env-root",
            "C.lean",
            "--public-module",
            "A.B",
            "--public-module",
            "C",
        ])
        .unwrap();
        let Cmd::EnvRoot { env_args, .. } = c.cmd else {
            panic!()
        };
        assert_eq!(env_args.public_modules, ["A.B", "C"]);
        parse(&["vkey"]).unwrap();
        parse(&["vkey", "--elf", "g.elf"]).unwrap();
        for program in ["single", "leaf", "agg"] {
            parse(&["vkey", "--program", program]).unwrap();
        }
        assert!(parse(&["vkey", "--program", "other"]).is_err());
        assert!(parse(&["vkey", "--program", "leaf", "--elf", "g.elf"]).is_err());
        assert!(parse(&["vkey", "--program", "leaf", "--checker", "both"]).is_err());
        parse(&["decode", "committed.bin"]).unwrap();
        assert!(parse(&["statement", "C.lean"]).is_err());
    }

    #[test]
    fn aggregate_offers_only_the_settings_it_uses() {
        parse(&["aggregate", "out"]).unwrap();
        let settings = [
            "--threads",
            "8",
            "--concurrency",
            "2",
            "--chunk-size-log2",
            "22",
        ];
        parse(&[&["aggregate", "out"], &settings[..]].concat()).unwrap();
        // Never proved on a card, and no replay workers to set for a run of a moment.
        assert!(parse(&["aggregate", "out", "--gpu"]).is_err());
        assert!(parse(&["aggregate", "out", "--emulation-workers", "2"]).is_err());
        // `prove-leaf` has both.
        parse(&["prove-leaf", "out", "--gpu", "--emulation-workers", "2"]).unwrap();
    }
}
