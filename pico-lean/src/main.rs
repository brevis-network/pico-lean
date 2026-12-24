//! `pico-lean`: prove with Pico that a public Lean 4 theorem has a proof the in-guest kernel
//! checker (nanoda_lib; with `--checker both`, con-ron as well) accepts, and verify such a proof,
//! without the Lean proof leaving the prover's machine. The default COMPRESS proof is not
//! zero-knowledge. See README.md.

mod checker;
mod gnark_build;
mod groth16;
mod heapsim;
mod layout;
mod lean;
mod precheck;
mod pretty;
mod prove;
mod public;
mod safety;
mod segments;
mod stmt;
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

/// The verifier's challenge, committed in the proof so it cannot be presented to anyone else.
/// Required by `prove` and `verify`; `statement` defaults to zeros.
#[derive(clap::Args, Debug)]
#[group(id = "verifier-challenge", multiple = false)]
struct ChallengeArg {
    /// 32 bytes of hex chosen by the verifier (e.g. `openssl rand -hex 32`).
    #[arg(long, value_name = "HEX32")]
    verifier_challenge: Option<String>,
    /// Use an all-zero challenge: the proof can then be replayed by anyone who holds it.
    #[arg(long)]
    no_verifier_challenge: bool,
}

impl ChallengeArg {
    fn resolve(&self) -> Result<Option<[u8; 32]>> {
        self.verifier_challenge
            .as_deref()
            .map(public::decode32)
            .transpose()
    }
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
    #[command(mut_group("verifier-challenge", |g| g.required(true)))]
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
        /// Testing (`test-faults` builds only): corrupt the guest input, `<kind>:<arg>`.
        #[arg(long = "fault", value_name = "KIND:ARG", hide = !cfg!(feature = "test-faults"))]
        faults: Vec<String>,
        #[command(flatten)]
        challenge_arg: ChallengeArg,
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
        /// Target chunk budget per COMPRESS proof segment (`0` disables automatic segmentation).
        /// A segment that cannot be brought under it is proved anyway, with a warning
        /// [default: 450, safely below Pico's single-proof Global LogUp limit].
        #[arg(long, value_name = "CHUNKS", default_value_t = prove::DEFAULT_SEGMENT_CHUNKS)]
        segment_chunks: u64,
    },
    /// Verify a proof directory against your own Challenge.lean and the expected vkey.
    #[command(mut_group("verifier-challenge", |g| g.required(true)))]
    Verify {
        public_dir: PathBuf,
        #[arg(long)]
        challenge: PathBuf,
        /// The theorem you expect, e.g. `Foo.my_add_comm` (required: the prover must not pick it).
        #[arg(long)]
        theorem: String,
        #[arg(long)]
        project: Option<PathBuf>,
        /// Expected guest program id, from a trusted `pico-lean vkey` or the README.
        #[arg(long)]
        vkey: String,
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
        #[command(flatten)]
        challenge_arg: ChallengeArg,
    },
    /// Print the PublicStatement a correct proof of the theorem commits (with an all-zero
    /// verifier challenge unless --verifier-challenge is given).
    Statement {
        challenge: PathBuf,
        #[arg(long)]
        theorem: String,
        #[arg(long)]
        project: Option<PathBuf>,
        #[command(flatten)]
        checker_arg: CheckerArg,
        #[command(flatten)]
        env_args: public::EnvArgs,
        #[command(flatten)]
        challenge_arg: ChallengeArg,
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
        /// An ELF to print the id of, instead of the embedded guest `--checker` selects.
        #[arg(long, conflicts_with = "checker")]
        elf: Option<PathBuf>,
        #[command(flatten)]
        checker_arg: CheckerArg,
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
        /// The guest heap the check of any one declaration may take; 0 for no limit.
        #[arg(long, value_name = "BYTES", default_value_t = 0)]
        declaration_heap: u64,
    },
    #[command(name = "__unfolded", hide = true)]
    Unfolded {
        export: PathBuf,
        request: PathBuf,
        witness: PathBuf,
        /// The private units to look at: `start` up to, not including, `end`.
        start: usize,
        end: usize,
        /// The guest heap the check of any one declaration may take; 0 for no limit.
        declaration_heap: u64,
    },
}

fn main() -> ExitCode {
    let cli = Cli::parse();
    safety::raise_open_file_limit();
    run(cli.cmd)
}

/// Runs a command and maps the outcome to the process exit code: `verify` has its own codes
/// (see [`verify::Failure`]), every other failure is 1.
fn run(cmd: Cmd) -> ExitCode {
    let r = match cmd {
        Cmd::Verify {
            public_dir,
            challenge,
            theorem,
            project,
            vkey,
            groth16: _,
            groth16_vk,
            checker_arg,
            env_args,
            challenge_arg,
        } => {
            let verifier_challenge = match challenge_arg.resolve() {
                Ok(c) => c,
                Err(e) => return failure(e),
            };
            return verify_cmd(verify::VerifyArgs {
                public_dir,
                challenge,
                project,
                vkey,
                groth16_vk,
                theorem,
                checker: checker_arg.checker,
                env_args,
                verifier_challenge,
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
            faults,
            challenge_arg,
            concurrency,
            threads,
            emulation_workers,
            chunk_size_log2,
            segment_chunks,
        } => challenge_arg.resolve().and_then(|verifier_challenge| {
            prove::run(prove::ProveArgs {
                verifier_challenge,
                concurrency,
                threads,
                emulation_workers,
                chunk_size_log2,
                segment_chunks,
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
                faults,
            })
        }),
        Cmd::Statement {
            challenge,
            theorem,
            project,
            checker_arg,
            env_args,
            challenge_arg,
        } => (|| {
            let verifier_challenge = challenge_arg.resolve()?.unwrap_or_default();
            let e = public::expectation(
                &challenge,
                project.as_deref(),
                &theorem,
                &env_args,
                verifier_challenge,
                checker_arg.checker,
            )?;
            print_statement(&e.statement)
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
        Cmd::Vkey { elf, checker_arg } => (|| {
            let given = elf.is_some();
            let elf = checker_arg.checker.load_elf(elf.as_deref())?;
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
            if let Ok(s) = stmt::PublicStatement::decode(&b) {
                print_statement(&s)
            } else {
                let seg = stmt::SegmentStatement::decode(&b)?;
                println!(
                    "{}",
                    serde_json::to_string_pretty(&vkey::segment_statement_json(&seg))?
                );
                Ok(())
            }
        })(),
        Cmd::Precheck {
            export,
            request,
            witness,
            heap_limit,
            checker,
            declaration_heap,
        } => {
            let heap = precheck::HeapLimits {
                whole: heap_limit,
                declaration: declaration_heap,
            };
            precheck::check_in_process(&export, &request, &witness, heap, checker)
        }
        Cmd::Unfolded {
            export,
            request,
            witness,
            start,
            end,
            declaration_heap,
        } => {
            precheck::unfolded_in_process(&export, &request, &witness, start..end, declaration_heap)
        }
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
    if args.verifier_challenge.is_none() {
        eprintln!("warning: expecting a zero verifier challenge: this proof may be a replay");
    }
    let checker = args.checker;
    match verify::run(args) {
        Ok(v) => {
            println!("theorem {} : {}", v.statement.target, v.target_type);
            print_statement(&v.statement).unwrap();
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

    const CH: &str = "0x0101010101010101010101010101010101010101010101010101010101010101";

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
        let c = parse(&[&base[..], &["--verifier-challenge", CH]].concat()).unwrap();
        match c.cmd {
            Cmd::Prove {
                file,
                out,
                gpu,
                execute_only,
                challenge_arg,
                ..
            } => {
                assert_eq!(file.unwrap(), PathBuf::from("MyProof.lean"));
                assert_eq!(out, PathBuf::from("pico-lean-out"));
                assert!(!gpu && !execute_only);
                assert_eq!(challenge_arg.resolve().unwrap(), Some([1; 32]));
            }
            other => panic!("{other:?}"),
        }
        let c = parse(
            &[
                &base[..],
                &["--no-verifier-challenge", "--concurrency", "1"],
            ]
            .concat(),
        )
        .unwrap();
        let Cmd::Prove {
            concurrency,
            precheck_timeout,
            ..
        } = &c.cmd
        else {
            panic!()
        };
        assert_eq!(concurrency.map(|n| n.get()), Some(1));
        assert_eq!(precheck_timeout.get(), 1800);
        assert!(parse(
            &[
                &base[..],
                &["--no-verifier-challenge", "--concurrency", "0"]
            ]
            .concat()
        )
        .is_err());
        // Only the two chunk sizes the whitelist ladder fits.
        for (k, ok) in [("21", false), ("22", true), ("23", true), ("24", false)] {
            let args = [
                &base[..],
                &["--no-verifier-challenge", "--chunk-size-log2", k],
            ]
            .concat();
            assert_eq!(parse(&args).is_ok(), ok, "--chunk-size-log2 {k}");
        }
        let Cmd::Prove { challenge_arg, .. } = c.cmd else {
            panic!()
        };
        assert_eq!(challenge_arg.resolve().unwrap(), None);
        // Exactly one of the two challenge flags.
        assert!(parse(&base).is_err());
        assert!(parse(
            &[
                &base[..],
                &["--verifier-challenge", CH, "--no-verifier-challenge"]
            ]
            .concat()
        )
        .is_err());
        // A malformed challenge parses but does not resolve.
        let c = parse(&[&base[..], &["--verifier-challenge", "0x12"]].concat()).unwrap();
        let Cmd::Prove { challenge_arg, .. } = c.cmd else {
            panic!()
        };
        assert!(challenge_arg.resolve().is_err());
        // The file may be replaced by --export, but one of them is required.
        let nc = "--no-verifier-challenge";
        assert!(parse(&["prove", "--theorem", "T", "--challenge", "C.lean", nc]).is_err());
        parse(&[
            "prove",
            "--theorem",
            "T",
            "--challenge",
            "C.lean",
            "--export",
            "e.ndjson",
            nc,
        ])
        .unwrap();
        // --theorem and --challenge are required.
        assert!(parse(&["prove", "MyProof.lean", "--challenge", "C.lean", nc]).is_err());
        assert!(parse(&["prove", "MyProof.lean", "--theorem", "T", nc]).is_err());
    }

    /// `--checker` defaults to the default guest everywhere, and takes only the two names.
    #[test]
    fn the_checker_is_nanoda_unless_asked() {
        let nc = "--no-verifier-challenge";
        let prove = [
            "prove",
            "P.lean",
            "--theorem",
            "T",
            "--challenge",
            "C.lean",
            nc,
        ];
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
            nc,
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
                    &[
                        "prove",
                        "P.lean",
                        "--theorem",
                        "T",
                        "--challenge",
                        "C.lean",
                        "--no-verifier-challenge",
                    ][..],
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
                        CH,
                        "--no-verifier-challenge",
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
    fn verify_needs_vkey_challenge_file_and_verifier_challenge() {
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
        // --theorem is required.
        assert!(parse(&[
            "verify",
            "out/public",
            "--challenge",
            "C.lean",
            "--vkey",
            "0x00",
            "--no-verifier-challenge"
        ])
        .is_err());
        parse(&[&ok[..], &["--verifier-challenge", CH]].concat()).unwrap();
        parse(&[&ok[..], &["--no-verifier-challenge"]].concat()).unwrap();
        assert!(parse(&ok).is_err());
        assert!(parse(&[
            "verify",
            "out/public",
            "--challenge",
            "C.lean",
            "--no-verifier-challenge"
        ])
        .is_err());
        assert!(parse(&[
            "verify",
            "out/public",
            "--vkey",
            "0x00",
            "--no-verifier-challenge"
        ])
        .is_err());
    }

    #[test]
    fn other_subcommands() {
        parse(&["statement", "C.lean", "--theorem", "T"]).unwrap();
        parse(&[
            "statement",
            "C.lean",
            "--theorem",
            "T",
            "--no-verifier-challenge",
        ])
        .unwrap();
        assert!(parse(&[
            "statement",
            "C.lean",
            "--theorem",
            "T",
            "--verifier-challenge",
            CH,
            "--no-verifier-challenge"
        ])
        .is_err());
        parse(&[
            "statement",
            "C.lean",
            "--theorem",
            "T",
            "--verifier-challenge",
            CH,
        ])
        .unwrap();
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
        parse(&["decode", "committed.bin"]).unwrap();
        assert!(parse(&["statement", "C.lean"]).is_err());
    }
}
