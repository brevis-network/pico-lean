//! `pico-lean`: prove with Pico that a public Lean 4 theorem has a proof the in-guest kernel
//! checker (nanoda_lib; with `--checker both`, con-ron as well) accepts, and verify such a proof,
//! without the Lean proof leaving the prover's machine. The default COMPRESS proof is not
//! zero-knowledge. See README.md.

mod advice;
mod checker;
mod cutter;
mod exclusive;
mod gnark_build;
mod groth16;
mod heapsim;
mod kept;
mod layout;
mod leaf;
mod lean;
mod onerun;
mod plonk;
mod precheck;
mod pretty;
mod profile;
mod prove;
mod public;
mod rows;
mod safety;
mod split;
mod splitprove;
mod stmt;
mod table;
mod threads;
mod verify;
mod vkey;
mod witness;
mod wrap;

use std::{path::PathBuf, process::ExitCode};

use anyhow::{bail, ensure, Context, Result};
use clap::{Parser, Subcommand};

use crate::{
    advice::{Kind::Usage, RefusedAs},
    checker::Checker,
};

#[global_allocator]
static ALLOC: heapsim::GuestHeapModel = heapsim::GuestHeapModel;

#[derive(Parser, Debug)]
#[command(
    name = "pico-lean",
    version,
    about = "Prove and verify Lean 4 theorems with Pico (COMPRESS by default, optional Groth16 or PLONK)"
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
    /// Check natively, then prove to COMPRESS (default, not zero-knowledge), Groth16 or PLONK.
    /// Writes <out>/public (hand to the verifier) and <out>/private (never share).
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
        #[arg(long, conflicts_with_all = ["groth16", "plonk"])]
        execute_only: bool,
        #[command(flatten)]
        wrap: WrapFlags,
        /// Testing: use this export as the private export instead of building the file.
        #[arg(long, value_name = "NDJSON")]
        export: Option<PathBuf>,
        /// Testing: skip the native precheck and go straight to the guest.
        #[arg(long)]
        skip_precheck: bool,
        /// Stop the native precheck after this many seconds and fail, proving nothing.
        #[arg(long, value_name = "SECONDS", default_value_t = PRECHECK_TIMEOUT)]
        precheck_timeout: std::num::NonZeroU64,
        /// Run the guest even when the precheck estimates it would run out of heap.
        #[arg(long)]
        ignore_heap_estimate: bool,
        /// Check, and prove, in several parts, to one proof: `auto` when one run would not fit
        /// (the default), `never` (one run or nothing), or `always` (several parts whatever the
        /// estimate says: for a proof that one run turned out not to hold). With --execute-only
        /// the parts are checked natively and stored, for `prove-leaf` and `aggregate`.
        #[arg(long, value_enum, value_name = "WHEN", conflicts_with = "checker")]
        split: Option<prove::SplitMode>,
        /// A cap on the predicted guest cycles of one part [default: none: a part is filled
        /// toward Pico's limit of global rows].
        #[arg(long, value_name = "CYCLES")]
        split_cycles: Option<std::num::NonZeroU64>,
        /// Budget of guest heap per part, in MiB [default: 85% of the guest's heap].
        #[arg(long, value_name = "MIB")]
        split_heap_mib: Option<std::num::NonZeroU64>,
        /// Do not overlap GPU leaf proving with CPU leaf row counting during a split proof:
        /// finish counting every leaf first, then prove the leaves.
        #[arg(long)]
        no_overlap: bool,
        /// Testing (`test-faults` builds only): corrupt the guest input, `<kind>:<arg>`.
        #[arg(long = "fault", value_name = "KIND:ARG", hide = !cfg!(feature = "test-faults"))]
        faults: Vec<String>,
        /// Chunk proofs in flight at once on a CPU; lower means less peak memory. It does nothing
        /// with --gpu [default: PROVE_CONCURRENCY, else the most, up to 4, that fit in RAM; see
        /// the README].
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
    /// proves the aggregator over them and writes <OUT>/public. With --groth16 or --plonk the
    /// aggregator's proof is wrapped, as `prove` wraps the proof it makes.
    Aggregate {
        /// The --out directory of the `prove --split` run.
        out: PathBuf,
        #[command(flatten)]
        how: HowToAggregate,
        #[command(flatten)]
        wrap: WrapFlags,
    },
    /// Print the prompt for a coding agent that the last refused `prove` on <OUT> wrote: what to
    /// change in the Lean code, with the project's files and its dry run filled in. The output
    /// is private: it can name a declaration of the proof, and is for your own agent only.
    Prompt {
        /// The --out directory of the refused `prove`.
        out: PathBuf,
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
        /// Require a PLONK proof. Never fall back to COMPRESS or Groth16.
        #[arg(long, requires = "plonk_vk", conflicts_with = "groth16")]
        plonk: bool,
        /// Trusted PLONK verifying key obtained independently of the proof directory.
        #[arg(long, requires = "plonk", value_name = "FILE")]
        plonk_vk: Option<PathBuf>,
        /// Accept a verifying key made from the unsafe test SRS. Tests only: anyone can forge
        /// proofs for such a key.
        #[arg(long, requires = "plonk")]
        plonk_test_keys: bool,
        /// Accept a verifying key that is not the one published for this build, on the word of
        /// whoever vouches for it.
        #[arg(long, requires = "plonk", conflicts_with = "plonk_test_keys")]
        plonk_unpublished_key: bool,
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
        /// Print the root, root modules and leaf count as JSON.
        #[arg(long)]
        json: bool,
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
    /// Make the SRS directory a PLONK `--setup` reads, with the gnark backend `--plonk` runs: the
    /// AZTEC Ignition SRS (downloads 2.3 GB of the ceremony's transcripts and checks them).
    PlonkSrs {
        dir: PathBuf,
        /// Make the unsafe test SRS instead, without network. Its secret is public: anyone can
        /// forge proofs for keys made from it.
        #[arg(long)]
        unsafe_test: bool,
    },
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
        /// The heap of the guest that checks a leaf, in bytes; 0 for none.
        heap: u64,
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
        #[arg(long)]
        workers: Option<std::num::NonZeroUsize>,
        #[arg(long)]
        stop_over: Option<u64>,
    },
    /// Persistent GPU worker of a card group during `prove --split`: builds one `LeafProver` on
    /// its `CUDA_VISIBLE_DEVICES`, proves ready leaf directories read from stdin into temporary
    /// `.part` files, and ends on EOF so its card memory is returned before the aggregator runs.
    #[command(name = "__prove-leaf-stream", hide = true)]
    ProveLeafStream {
        out: PathBuf,
        #[arg(long, default_value_t = 0)]
        worker_index: usize,
        #[command(flatten)]
        how: HowToProve,
    },
    /// The aggregator's proof during `prove`, on the one card of its `CUDA_VISIBLE_DEVICES`: kept
    /// under `private/release`, for the `prove` that waits for it.
    #[command(name = "__aggregate", hide = true)]
    AggregateChild {
        out: PathBuf,
        #[command(flatten)]
        how: HowToProve,
        /// Make the input of a Groth16 wrap.
        #[arg(long, conflicts_with = "plonk")]
        groth16: bool,
        /// Make the input of a PLONK wrap.
        #[arg(long)]
        plonk: bool,
    },
    /// The memory tier of the cards, learned as a process that proves leaves learns it, for a
    /// process that keeps off the cards itself. Prints the tier in GB.
    #[command(name = "__card-tier", hide = true)]
    CardTier {
        chunk_log2: u8,
        #[arg(long)]
        concurrency: Option<std::num::NonZeroUsize>,
        #[arg(long)]
        emulation_workers: Option<std::num::NonZeroUsize>,
    },
    /// The single-run guest in the emulator, for its exact count of global rows. The salt is
    /// read from standard input.
    #[command(name = "__run-emulate", hide = true)]
    RunEmulate {
        request: PathBuf,
        export: PathBuf,
        witness: PathBuf,
        chunk_log2: u8,
        counters: std::num::NonZeroUsize,
        #[arg(value_enum)]
        checker: Checker,
        /// Units of global rows after which the run is stopped.
        stop_over: u64,
        /// The guest's ELF, where it is not the checker's embedded one.
        elf: Option<PathBuf>,
        #[arg(long)]
        workers: Option<std::num::NonZeroUsize>,
    },
}

/// The default of `--precheck-timeout`.
const PRECHECK_TIMEOUT: std::num::NonZeroU64 =
    std::num::NonZeroU64::new(advice::DEFAULT_PRECHECK_TIMEOUT).unwrap();

/// How `prove-leaf` and `aggregate` prove: the settings of `prove`.
#[derive(clap::Args, Debug)]
struct HowToProve {
    /// Prove on the GPU (needs a build with `--features cuda`).
    #[arg(long)]
    gpu: bool,
    /// Chunk proofs in flight at once on a CPU; lower means less peak memory. It does nothing
    /// with --gpu [default: PROVE_CONCURRENCY, else the most, up to 4, that fit in RAM].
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
            emulation_workers: self.emulation_workers,
            chunk_size_log2: self.chunk_size_log2,
            faults: self.faults,
        }
    }
}

/// The optional gnark wrap of the proof a command makes: `prove`'s, and `aggregate`'s for a
/// proof made in several parts. One set of flags for both.
#[derive(clap::Args, Debug)]
struct WrapFlags {
    /// Prove through Pico wrap and run gnark, to a Groth16 proof. The gnark backend is
    /// `pico-gnark` from PATH or, without one, built on first use (needs Go 1.24 or later);
    /// PICO_GNARK_BIN or PICO_GNARK_IMAGE names another.
    #[arg(long, group = "wrap", requires = "keys")]
    groth16: bool,
    /// The same with PLONK in place of Groth16, under keys computed from a public SRS.
    #[arg(long, group = "wrap", requires = "keys", conflicts_with = "groth16")]
    plonk: bool,
    /// Key directory of the chosen wrap. Supply existing keys, or make them with --setup.
    #[arg(long, requires = "wrap", value_name = "DIR")]
    keys: Option<PathBuf>,
    /// Make the keys in a new --keys directory. Groth16: test-only keys, never for
    /// production. PLONK: computed from --srs.
    #[arg(long, requires = "wrap")]
    setup: bool,
    /// PLONK --setup: the SRS directory, made by `pico-lean plonk-srs`.
    #[arg(
        long,
        requires_all = ["plonk", "setup"],
        conflicts_with = "groth16",
        required_if_eq_all = [("plonk", "true"), ("setup", "true")],
        value_name = "DIR"
    )]
    srs: Option<PathBuf>,
}

impl WrapFlags {
    /// The wrap these flags ask for, if any. `execute_only`: the command makes no proof. A
    /// combination that is refused is refused from the command line alone.
    fn options(self, execute_only: bool) -> Result<Option<wrap::Options>> {
        wrap_options(
            self.groth16,
            self.plonk,
            self.keys,
            self.setup,
            self.srs,
            execute_only,
        )
        .refused_as(Usage)
    }
}

/// How `aggregate` proves: the settings of `prove-leaf` that do something for it. There is no
/// `--emulation-workers`, because its guest runs for a moment on one thread.
#[derive(clap::Args, Debug)]
struct HowToAggregate {
    /// Prove on the GPU, on the first card of CUDA_VISIBLE_DEVICES (needs a build with
    /// `--features cuda`).
    #[arg(long)]
    gpu: bool,
    /// Recursion proofs in flight at once on a CPU; lower means less peak memory. It does nothing
    /// with --gpu [default: PROVE_CONCURRENCY, else the most, up to 4, that fit in RAM].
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
            gpu: self.gpu,
            concurrency: self.concurrency,
            emulation_workers: None,
            chunk_size_log2: self.chunk_size_log2,
            faults: self.faults,
        }
    }
}

fn main() -> ExitCode {
    // Run as the `tar` of a `--from-source` run of this program: it records the call and
    // unpacks nothing.
    if let Some(code) = lean::as_the_tar_of_a_run() {
        return ExitCode::from(code);
    }
    let cli = Cli::parse();
    safety::raise_open_file_limit();
    run(cli.cmd)
}

/// Runs a command and maps the outcome to the process exit code: `verify` has its own codes
/// (see [`verify::Failure`]), every other failure is 1.
fn run(cmd: Cmd) -> ExitCode {
    if matches!(&cmd, Cmd::Aggregate { how, .. } if how.gpu) {
        splitprove::see_one_card();
    }
    // A `prove-leaf`, `__prove-leaf-stream` or `__aggregate` that another `pico-lean` started as
    // the worker of its cards is its child: like every child it ends with its parent, first thing,
    // before it takes a lock or starts a thread. Whether that parent is there to take at its word,
    // and what it said.
    let worker = matches!(
        cmd,
        Cmd::ProveLeaf { .. } | Cmd::ProveLeafStream { .. } | Cmd::AggregateChild { .. }
    ) && splitprove::is_card_worker();
    let under_its_holder = worker && {
        let parent_is_there = precheck::end_with_parent();
        exclusive::told_that_the_parent_holds_out() && parent_is_there
    };
    // One pico-lean at a time works on an output directory: held until the command ends.
    let lock = match &cmd {
        Cmd::Prove { out, .. } => exclusive::for_command(out, false, true),
        Cmd::Aggregate { out, .. } => exclusive::for_command(out, false, false),
        // The worker of a card works under the lock of the `prove` that started it.
        Cmd::ProveLeaf { out, .. }
        | Cmd::ProveLeafStream { out, .. }
        | Cmd::AggregateChild { out, .. }
            if worker =>
        {
            exclusive::for_worker(out, under_its_holder)
        }
        Cmd::ProveLeafStream { .. } => Err(anyhow::anyhow!(
            "`__prove-leaf-stream` is an internal card worker command"
        )),
        Cmd::AggregateChild { .. } => Err(anyhow::anyhow!(
            "`__aggregate` is an internal card worker command"
        )),
        Cmd::ProveLeaf { out, .. } => exclusive::for_command(out, true, false),
        _ => Ok(None),
    };
    // The three commands that make a proof end a refused run with what to do next.
    let advised = matches!(
        cmd,
        Cmd::Prove { .. } | Cmd::ProveLeaf { .. } | Cmd::Aggregate { .. }
    );
    let _lock = match lock {
        Ok(lock) => lock,
        Err(e) => return refusal(e),
    };
    // Pico's work runs on rayon's global pool, which is fixed at its first use: built here,
    // before anything touches rayon, with the stack that work needs.
    if let Some(workers) = workers_of(&cmd) {
        if let Err(e) = threads::build_global_pool(workers) {
            return failure(e);
        }
    }
    let r = match cmd {
        Cmd::Verify {
            public_dir,
            challenge,
            theorem,
            project,
            vkeys,
            groth16,
            groth16_vk,
            plonk,
            plonk_vk,
            plonk_test_keys,
            plonk_unpublished_key,
            checker_arg,
            env_args,
        } => {
            let accept = plonk_accept(plonk_test_keys, plonk_unpublished_key);
            let wrap = match accept
                .and_then(|accept| wrap_trust(groth16, groth16_vk, plonk, plonk_vk, accept))
            {
                Ok(w) => w,
                Err(e) => return failure(e),
            };
            return verify_cmd(verify::VerifyArgs {
                public_dir,
                challenge,
                project,
                vkeys,
                wrap,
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
            wrap,
            export,
            skip_precheck,
            precheck_timeout,
            ignore_heap_estimate,
            split,
            split_cycles,
            split_heap_mib,
            no_overlap,
            faults,
            concurrency,
            threads,
            emulation_workers,
            chunk_size_log2,
        } => wrap.options(execute_only).and_then(|wrap| {
            prove::run(prove::ProveArgs {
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
                wrap,
                export,
                skip_precheck,
                precheck_timeout,
                ignore_heap_estimate,
                split,
                split_cycles,
                split_heap_mib,
                no_overlap,
                faults,
            })
        }),
        Cmd::ProveLeaf {
            out,
            leaves,
            execute_only,
            uncounted,
            how,
        } => prove::prove_leaves_cmd(how.stored(out), &leaves, execute_only, uncounted),
        Cmd::ProveLeafStream {
            out,
            worker_index,
            how,
        } => prove::prove_leaf_stream_cmd(how.stored(out), worker_index),
        Cmd::AggregateChild {
            out,
            how,
            groth16,
            plonk,
        } => {
            let wrap = match (groth16, plonk) {
                (true, _) => Some(wrap::System::Groth16),
                (_, true) => Some(wrap::System::Plonk),
                _ => None,
            };
            let dir = layout::Layout::new(&out).private("split");
            let done = prove::aggregate_child_cmd(how.stored(out), wrap);
            // The `prove` that waits says why, with what to do about it.
            if done
                .as_ref()
                .is_err_and(|e| splitprove::leave_failure(&dir, e).is_ok())
            {
                return ExitCode::FAILURE;
            }
            done
        }
        Cmd::Aggregate { out, how, wrap } => wrap
            .options(false)
            .and_then(|wrap| prove::aggregate_cmd(how.stored(out), wrap)),
        Cmd::Prompt { out } => advice::print_prompt(&out),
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
            json,
            project,
            env_args,
        } => (|| {
            let project = lean::find_project(&challenge, project.as_deref())?;
            let mut tc = lean::Toolchain::locate(&project)?;
            tc.compile_from_source(&project, &env_args.from_source)?;
            let env = public::public_env(&project, &tc, &challenge, &env_args)?;
            if json {
                println!(
                    "{}",
                    serde_json::json!({
                        "root": stmt::hex32(&env.root),
                        "modules": env.modules,
                        "leaves": env.leaf_count(),
                    })
                );
                return Ok(());
            }
            println!("{}", stmt::hex32(&env.root));
            eprintln!(
                "{}; axiom whitelist: {}",
                public::size_of(&env),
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
        Cmd::PlonkSrs { dir, unsafe_test } => plonk::build_srs(&dir, unsafe_test),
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
            heap,
        } => profile::profile_in_process(&export, &request, &witness, &out, heap),
        Cmd::LeafPrecheck { dir, heap_limit } => leaf::check_in_process(&dir, heap_limit),
        Cmd::LeafEmulate {
            dir,
            chunk_log2,
            counters,
            workers,
            stop_over,
        } => leaf::emulate_in_process(&dir, chunk_log2, counters, workers, stop_over),
        Cmd::CardTier {
            chunk_log2,
            concurrency,
            emulation_workers,
        } => splitprove::card_tier_child(chunk_log2, concurrency, emulation_workers),
        Cmd::RunEmulate {
            request,
            export,
            witness,
            chunk_log2,
            counters,
            checker,
            stop_over,
            elf,
            workers,
        } => onerun::emulate_in_process(
            [&request, &export, &witness],
            chunk_log2,
            counters,
            workers,
            checker,
            stop_over,
            elf.as_deref(),
        ),
    };
    match r {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) if advised => refusal(e),
        Err(e) => failure(e),
    }
}

/// For a command that can reach Pico's prover, key generation or emulator: how many workers
/// rayon's pool gets (`Some(None)`: rayon's own count). `None` for a command that cannot, which
/// builds no pool.
fn workers_of(cmd: &Cmd) -> Option<Option<std::num::NonZeroUsize>> {
    match cmd {
        // The prover, with as many workers as `--threads` says.
        Cmd::Prove { threads, .. } => Some(*threads),
        Cmd::ProveLeaf { how, .. }
        | Cmd::ProveLeafStream { how, .. }
        | Cmd::AggregateChild { how, .. } => Some(how.threads),
        Cmd::Aggregate { how, .. } => Some(how.threads),
        // Pico's verifier, and key generation for a program id.
        Cmd::Verify { .. } | Cmd::Vkey { .. } => Some(None),
        // Nothing of Pico's is on its path. It prints what `verify` checks against, and is
        // kept with it.
        Cmd::Statement { .. } => Some(None),
        // A guest in Pico's emulator, in a child process: bound its Rayon pool to its share of
        // threads when `--workers` names its replay workers, so N concurrent emulation children
        // do not each spawn a full-machine Rayon pool.
        Cmd::LeafEmulate {
            workers: Some(w),
            counters,
            ..
        }
        | Cmd::RunEmulate {
            workers: Some(w),
            counters,
            ..
        } => Some(std::num::NonZeroUsize::new(
            w.get().saturating_add(counters.get()).clamp(2, 32),
        )),
        Cmd::LeafEmulate { .. } | Cmd::RunEmulate { .. } => Some(None),
        // Pico's prover, made on the cards in a child process to learn their memory tier.
        Cmd::CardTier { .. } => Some(None),
        // Lean's files, a stored prompt, gnark, and the native checks, which run on a thread of
        // their own size.
        Cmd::EnvRoot { .. }
        | Cmd::Decode { .. }
        | Cmd::Prompt { .. }
        | Cmd::PlonkSrs { .. }
        | Cmd::Precheck { .. }
        | Cmd::Unsealed { .. }
        | Cmd::Profile { .. }
        | Cmd::LeafPrecheck { .. } => None,
    }
}

/// The prover's wrap choice, decided from every flag that bears on it; any other combination is
/// refused. The clap attributes give the usual mistakes a usage message, but they are not relied
/// on: clap waives a `requires` whose target conflicts with a flag that is present.
fn wrap_options(
    groth16: bool,
    plonk: bool,
    keys: Option<PathBuf>,
    setup: bool,
    srs: Option<PathBuf>,
    execute_only: bool,
) -> Result<Option<wrap::Options>> {
    let system = match (groth16, plonk) {
        (false, false) => {
            ensure!(
                keys.is_none() && !setup && srs.is_none(),
                "--keys, --setup and --srs belong to --groth16 or --plonk"
            );
            return Ok(None);
        }
        (true, false) => wrap::System::Groth16,
        (false, true) => wrap::System::Plonk,
        (true, true) => bail!("give --groth16 or --plonk, not both"),
    };
    ensure!(!execute_only, "--execute-only makes no proof to wrap");
    let keys = keys.context("--groth16 and --plonk need --keys")?;
    ensure!(
        srs.is_some() == (system == wrap::System::Plonk && setup),
        "--srs is the input of a PLONK --setup: give it with --plonk --setup, and only there"
    );
    Ok(Some(match system {
        wrap::System::Groth16 => wrap::Options::Groth16(groth16::Options { keys, setup }),
        wrap::System::Plonk => wrap::Options::Plonk(plonk::Options { keys, setup, srs }),
    }))
}

/// Which PLONK keys besides the published one the verifier takes, from its two flags.
fn plonk_accept(test_keys: bool, unpublished: bool) -> Result<plonk::Accept> {
    Ok(match (test_keys, unpublished) {
        (false, false) => plonk::Accept::Published,
        (true, false) => plonk::Accept::TestKeys,
        (false, true) => plonk::Accept::Unpublished,
        (true, true) => bail!("give one of --plonk-test-keys and --plonk-unpublished-key"),
    })
}

/// The verifier's wrap choice, decided from all six flags: a system's flag and its trusted key
/// go together, and any other combination is refused. Falling back to COMPRESS on a mix would
/// print VERIFIED for a check the verifier did not ask for, and clap does not exclude the mixes:
/// it waives a `requires` whose target conflicts with a flag that is present, so
/// `--groth16 --groth16-vk G --plonk-vk P` parses.
fn wrap_trust(
    groth16: bool,
    groth16_vk: Option<PathBuf>,
    plonk: bool,
    plonk_vk: Option<PathBuf>,
    accept: plonk::Accept,
) -> Result<Option<wrap::Trust>> {
    use plonk::Accept::Published;
    Ok(match (groth16, groth16_vk, plonk, plonk_vk, accept) {
        (false, None, false, None, Published) => None,
        (true, Some(vk), false, None, Published) => Some(wrap::Trust::Groth16(vk)),
        (false, None, true, Some(vk), accept) => {
            Some(wrap::Trust::Plonk(plonk::Trust { vk, accept }))
        }
        _ => bail!(
            "give either --groth16 --groth16-vk FILE or --plonk --plonk-vk FILE \
             [--plonk-test-keys | --plonk-unpublished-key]"
        ),
    })
}

fn failure(e: anyhow::Error) -> ExitCode {
    eprintln!("error: {e:#}");
    ExitCode::FAILURE
}

/// The failure of `prove`, `prove-leaf` or `aggregate`: the error, then what its kind tells the
/// user to do next (`advice`). The path of a leaf's file is given without the leaf's units.
fn refusal(e: anyhow::Error) -> ExitCode {
    eprintln!("error: {}", leaf::without_units(&format!("{e:#}")));
    for line in advice::lines(&e) {
        eprintln!("{line}");
    }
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
    if matches!(&args.wrap, Some(wrap::Trust::Plonk(trust)) if trust.accept == plonk::Accept::TestKeys)
    {
        eprintln!(
            "warning: --plonk-test-keys: a verifying key made from the unsafe test SRS is accepted, \
             and anyone can forge proofs for such a key"
        );
    }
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

    /// Every subset of `flags` (each a flag with its value, if it takes one), as arguments.
    fn subsets<'a>(flags: &[&'a [&'a str]]) -> Vec<Vec<&'a str>> {
        (0..1u32 << flags.len())
            .map(|mask| {
                flags
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| mask & (1 << i) != 0)
                    .flat_map(|(_, f)| f.iter().copied())
                    .collect()
            })
            .collect()
    }

    // Over all 64 combinations of the verifier's six wrap flags, five are accepted, and each
    // checks what its flags say. In particular no mix of the two systems falls back to COMPRESS.
    #[test]
    fn the_verifier_checks_what_its_flags_ask_for_or_nothing() {
        let flags: [&[&str]; 6] = [
            &["--groth16"],
            &["--groth16-vk", "g"],
            &["--plonk"],
            &["--plonk-vk", "p"],
            &["--plonk-test-keys"],
            &["--plonk-unpublished-key"],
        ];
        let mut accepted = Vec::new();
        for opts in subsets(&flags) {
            let args = [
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
                &opts,
            ]
            .concat();
            let Ok(c) = parse(&args) else { continue };
            let Cmd::Verify {
                groth16,
                groth16_vk,
                plonk,
                plonk_vk,
                plonk_test_keys,
                plonk_unpublished_key,
                ..
            } = c.cmd
            else {
                panic!()
            };
            let Ok(trust) = plonk_accept(plonk_test_keys, plonk_unpublished_key)
                .and_then(|accept| wrap_trust(groth16, groth16_vk, plonk, plonk_vk, accept))
            else {
                continue;
            };
            let chosen = match trust {
                None => "COMPRESS".to_string(),
                Some(wrap::Trust::Groth16(vk)) => format!("Groth16 under {}", vk.display()),
                Some(wrap::Trust::Plonk(t)) => {
                    format!("PLONK under {}, {:?}", t.vk.display(), t.accept)
                }
            };
            accepted.push((opts.join(" "), chosen));
        }
        let expected = [
            ("", "COMPRESS"),
            ("--groth16 --groth16-vk g", "Groth16 under g"),
            ("--plonk --plonk-vk p", "PLONK under p, Published"),
            (
                "--plonk --plonk-vk p --plonk-test-keys",
                "PLONK under p, TestKeys",
            ),
            (
                "--plonk --plonk-vk p --plonk-unpublished-key",
                "PLONK under p, Unpublished",
            ),
        ]
        .map(|(flags, chosen)| (flags.to_string(), chosen.to_string()));
        assert_eq!(accepted, expected);

        // What clap lets through is refused by the choice itself, never read as COMPRESS:
        // both keys with one mode flag, and the test-key flag beside Groth16.
        let (g, p) = (|| Some(PathBuf::from("g")), || Some(PathBuf::from("p")));
        assert!(parse(&[
            "verify",
            "public",
            "--theorem",
            "T",
            "--challenge",
            "C.lean",
            "--vkey",
            ID,
            "--groth16",
            "--groth16-vk",
            "g",
            "--plonk-vk",
            "p"
        ])
        .is_ok());
        use plonk::Accept::{Published, TestKeys, Unpublished};
        assert!(wrap_trust(true, g(), false, p(), Published).is_err());
        assert!(wrap_trust(false, g(), true, p(), Published).is_err());
        for accept in [TestKeys, Unpublished] {
            assert!(wrap_trust(true, g(), false, None, accept).is_err());
            assert!(wrap_trust(false, None, false, None, accept).is_err());
        }
        assert!(wrap_trust(true, None, false, None, Published).is_err());
        assert!(wrap_trust(false, None, true, None, Published).is_err());
        assert!(plonk_accept(true, true).is_err());
    }

    /// `aggregate` takes the wrap of the proof it makes by the flags `prove` takes it by.
    #[test]
    fn aggregate_takes_the_wrap_flags_of_prove() {
        let wrap = |opts: &[&str]| {
            let c = parse(&[&["aggregate", "out"][..], opts].concat()).ok()?;
            let Cmd::Aggregate { wrap, .. } = c.cmd else {
                panic!()
            };
            wrap.options(false).ok()
        };
        assert!(matches!(wrap(&[]), Some(None)));
        assert!(matches!(
            wrap(&["--groth16", "--keys", "k"]),
            Some(Some(wrap::Options::Groth16(_)))
        ));
        assert!(matches!(
            wrap(&["--plonk", "--keys", "k", "--setup", "--srs", "s"]),
            Some(Some(wrap::Options::Plonk(_)))
        ));
        let refused: [&[&str]; 5] = [
            &["--groth16"],
            &["--keys", "k"],
            &["--groth16", "--plonk", "--keys", "k"],
            &["--plonk", "--keys", "k", "--setup"],
            &["--groth16", "--keys", "k", "--srs", "s"],
        ];
        for opts in refused {
            assert!(wrap(opts).is_none(), "{opts:?}");
        }
    }

    // The same for the prover's six flags: of the 64 combinations, six are accepted.
    #[test]
    fn the_prover_wraps_as_its_flags_ask_or_not_at_all() {
        let flags: [&[&str]; 6] = [
            &["--groth16"],
            &["--plonk"],
            &["--keys", "k"],
            &["--setup"],
            &["--srs", "s"],
            &["--execute-only"],
        ];
        let mut accepted = Vec::new();
        for opts in subsets(&flags) {
            let args = [
                &["prove", "P.lean", "--theorem", "T", "--challenge", "C.lean"][..],
                &opts,
            ]
            .concat();
            let Ok(c) = parse(&args) else { continue };
            let Cmd::Prove {
                wrap, execute_only, ..
            } = c.cmd
            else {
                panic!()
            };
            let Ok(wrap) = wrap.options(execute_only) else {
                continue;
            };
            let chosen = match wrap {
                None if execute_only => "execute only".to_string(),
                None => "COMPRESS".to_string(),
                Some(wrap::Options::Groth16(o)) => format!("Groth16, setup {}", o.setup),
                Some(wrap::Options::Plonk(o)) => {
                    format!("PLONK, setup {}, srs {}", o.setup, o.srs.is_some())
                }
            };
            accepted.push((opts.join(" "), chosen));
        }
        let expected = [
            ("", "COMPRESS"),
            ("--groth16 --keys k", "Groth16, setup false"),
            ("--plonk --keys k", "PLONK, setup false, srs false"),
            ("--groth16 --keys k --setup", "Groth16, setup true"),
            (
                "--plonk --keys k --setup --srs s",
                "PLONK, setup true, srs true",
            ),
            ("--execute-only", "execute only"),
        ]
        .map(|(flags, chosen)| (flags.to_string(), chosen.to_string()));
        assert_eq!(accepted, expected);

        // Whatever clap lets through, the choice itself refuses a mix.
        let k = || Some(PathBuf::from("k"));
        let s = || Some(PathBuf::from("s"));
        assert!(wrap_options(true, true, k(), false, None, false).is_err());
        assert!(wrap_options(false, false, k(), false, None, false).is_err());
        assert!(wrap_options(false, false, None, true, None, false).is_err());
        assert!(wrap_options(true, false, None, false, None, false).is_err());
        assert!(wrap_options(true, false, k(), true, s(), false).is_err());
        assert!(wrap_options(false, true, k(), true, None, false).is_err());
        assert!(wrap_options(false, true, k(), false, s(), false).is_err());
        assert!(wrap_options(false, true, k(), false, None, true).is_err());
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
        let c = parse(&["plonk-srs", "srs"]).unwrap();
        assert!(matches!(
            c.cmd,
            Cmd::PlonkSrs {
                unsafe_test: false,
                ..
            }
        ));
        let c = parse(&["plonk-srs", "srs", "--unsafe-test"]).unwrap();
        assert!(matches!(
            c.cmd,
            Cmd::PlonkSrs {
                unsafe_test: true,
                ..
            }
        ));
        assert!(parse(&["plonk-srs"]).is_err());
        assert!(parse(&["statement", "C.lean"]).is_err());
    }

    /// Which commands build rayon's pool, and with how many workers.
    #[test]
    fn a_command_that_can_reach_pico_builds_the_pool_for_its_work() {
        let workers = |args: &[&str]| workers_of(&parse(args).unwrap().cmd);
        let count = |n| Some(std::num::NonZeroUsize::new(n));
        let prove = ["prove", "P.lean", "--theorem", "T", "--challenge", "C.lean"];
        assert_eq!(workers(&prove), Some(None));
        assert_eq!(
            workers(&[&prove[..], &["--threads", "8"]].concat()),
            count(8)
        );
        assert_eq!(workers(&["prove-leaf", "out", "--threads", "3"]), count(3));
        assert_eq!(workers(&["aggregate", "out", "--threads", "2"]), count(2));
        assert_eq!(workers(&["aggregate", "out"]), Some(None));
        assert_eq!(workers(&["__aggregate", "out", "--threads", "5"]), count(5));
        assert_eq!(workers(&["__aggregate", "out", "--plonk"]), Some(None));
        let verify = [
            "verify",
            "public",
            "--theorem",
            "T",
            "--challenge",
            "C.lean",
        ];
        assert_eq!(
            workers(&[&verify[..], &["--vkey", ID]].concat()),
            Some(None)
        );
        assert_eq!(workers(&["vkey"]), Some(None));
        assert_eq!(workers(&["vkey", "--elf", "guest.elf"]), Some(None));
        assert_eq!(
            workers(&["statement", "C.lean", "--theorem", "T"]),
            Some(None)
        );
        // The children that run a guest in the emulator, and not those of the native checks.
        assert_eq!(workers(&["__leaf-emulate", "leaf", "23", "4"]), Some(None));
        assert_eq!(
            workers(&["__leaf-emulate", "leaf", "23", "4", "--workers", "3"]),
            count(7)
        );
        assert_eq!(workers(&["__card-tier", "23"]), Some(None));
        let told = ["--concurrency", "1", "--emulation-workers", "2"];
        let tier = [&["__card-tier", "22"][..], &told].concat();
        assert_eq!(workers(&tier), Some(None));
        let run = ["__run-emulate", "r", "e", "w", "23", "4", "nanoda", "9"];
        assert_eq!(workers(&run), Some(None));
        assert_eq!(workers(&["__leaf-precheck", "leaf", "0"]), None);
        assert_eq!(workers(&["__precheck", "e", "r", "w", "0", "nanoda"]), None);
        assert_eq!(workers(&["__unsealed", "e", "r", "w"]), None);
        assert_eq!(workers(&["__profile", "e", "r", "w", "out", "0"]), None);
        assert_eq!(workers(&["decode", "committed.bin"]), None);
        assert_eq!(workers(&["prompt", "out"]), None);
        assert_eq!(workers(&["env-root", "C.lean"]), None);
        assert_eq!(workers(&["plonk-srs", "srs"]), None);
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
        parse(&["aggregate", "out", "--gpu"]).unwrap();
        // No replay workers to set for a run of a moment.
        assert!(parse(&["aggregate", "out", "--emulation-workers", "2"]).is_err());
        // `prove-leaf` has both.
        parse(&["prove-leaf", "out", "--gpu", "--emulation-workers", "2"]).unwrap();
    }
}
