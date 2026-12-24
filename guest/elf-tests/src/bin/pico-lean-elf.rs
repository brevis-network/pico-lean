//! A small tool over the guest ELFs, for the build script and the tests:
//!
//! ```text
//! pico-lean-elf id [ELF]...       the program id of each ELF (default: the three committed
//!                                 ones), as `pico-lean vkey --elf` prints it
//! pico-lean-elf run ELF INPUT...  run an ELF in the emulator, each INPUT file one element of
//!                                 its input; exit status 1 if the guest did not halt with 0
//! pico-lean-elf check ELF...     whether each ELF commits and halts only through the SDK's
//!                                 halt, and the syscalls it can make
//! pico-lean-elf agg-cost LEAVES ASSUMED ESTABLISHED
//!                                 the aggregator's cycles on a made-up request: LEAVES leaves,
//!                                 each with ASSUMED and ESTABLISHED list entries
//! ```

use std::process::ExitCode;

use pico_lean_elf_tests::{compile, emulate, id_hex, program_id, sha256, text::Text, Guest};
use pico_lean_statement::{name_key_of_str, AggLeaf, AggRequest, ListEntry, TargetReport};

/// What the guest prints, which the emulator hands to the `log` facade line by line, and
/// nothing else of the emulator's own log.
struct GuestOutput;

impl log::Log for GuestOutput {
    fn enabled(&self, _: &log::Metadata<'_>) -> bool {
        true
    }

    fn log(&self, record: &log::Record<'_>) {
        let line = record.args().to_string();
        if line.starts_with("stdout> ") || line.starts_with("stderr> ") {
            eprintln!("guest {line}");
        }
    }

    fn flush(&self) {}
}

fn main() -> ExitCode {
    log::set_logger(&GuestOutput).expect("no logger yet");
    log::set_max_level(log::LevelFilter::Info);
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.first().map(String::as_str) {
        Some("id") => id(&args[1..]),
        Some("run") if args.len() >= 2 => run(&args[1], &args[2..]),
        Some("check") if args.len() >= 2 => check(&args[1..]),
        Some("agg-cost") if args.len() == 4 => agg_cost(&args[1..]),
        _ => {
            eprintln!(
                "usage: pico-lean-elf id [ELF]... | run ELF INPUT... | check ELF... | agg-cost LEAVES ASSUMED ESTABLISHED"
            );
            ExitCode::from(2)
        }
    }
}

fn read(path: &str) -> Vec<u8> {
    std::fs::read(path).unwrap_or_else(|e| panic!("{path}: {e}"))
}

fn id(paths: &[String]) -> ExitCode {
    if paths.is_empty() {
        for guest in Guest::ALL {
            let elf = guest.elf();
            println!(
                "{}  {}  sha256 {}",
                id_hex(&program_id(&elf)),
                guest.file_name(),
                hex::encode(sha256(&elf))
            );
        }
    } else {
        // One ELF: the id alone, as `pico-lean vkey --elf` prints it.
        for path in paths {
            println!("{}", id_hex(&program_id(&read(path))));
        }
    }
    ExitCode::SUCCESS
}

fn run(elf: &str, inputs: &[String]) -> ExitCode {
    let program = compile(&read(elf));
    let inputs: Vec<Vec<u8>> = inputs.iter().map(|path| read(path)).collect();
    match emulate(&program, &inputs) {
        Ok(run) => {
            println!("cycles {}", run.cycles);
            println!("chunks {}", run.chunks);
            println!("committed {}", hex::encode(&run.committed));
            println!("deferred_digest {:?}", run.deferred_digest);
            ExitCode::SUCCESS
        }
        Err(refused) => {
            println!(
                "refused: exit code {:?}: {}",
                refused.exit_code, refused.message
            );
            ExitCode::from(1)
        }
    }
}

fn check(paths: &[String]) -> ExitCode {
    let mut all = true;
    for path in paths {
        let text = Text::read(&read(path));
        match text.halt() {
            Ok(halt) => println!(
                "{path}: passes: 8 COMMIT, 8 COMMIT_DEFERRED_PROOFS and 1 HALT ecall, {:#x} to \
                 {:#x}, in {}",
                halt.first_commit, halt.halt, halt.function
            ),
            Err(e) => {
                all = false;
                println!("{path}: REFUSED: {e}");
            }
        }
        let sites = text.ecalls();
        let codes: Vec<String> = match text.syscalls() {
            Ok(by_code) => by_code
                .iter()
                .map(|(code, sites)| format!("{code:#x} x{}", sites.len()))
                .collect(),
            Err(e) => vec![e],
        };
        println!(
            "{path}: {} ecall(s): {}; {} jump(s) on a computed address",
            sites.len(),
            codes.join(", "),
            text.indirect_jumps()
        );
    }
    if all {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}

/// A request the aggregator accepts, of a chosen size: leaf `i` establishes `established`
/// names of its own and assumes the first `assumed` names of leaf `i - 1` (the first leaf
/// assumes nothing). The last leaf reports the target, its first name.
fn made_up_request(leaves: usize, assumed: usize, established: usize) -> AggRequest {
    assert!(leaves >= 1 && established >= 1 && assumed <= established);
    let entry = |leaf: usize, i: usize| ListEntry {
        key: name_key_of_str(&format!("Proof.Part{leaf}.lemma_{i}")),
        digest: sha256(format!("{leaf}/{i}").as_bytes()),
    };
    let target = format!("Proof.Part{}.lemma_0", leaves - 1);
    AggRequest {
        checker: 0,
        target,
        public_env_root: [0xc3; 32],
        axiom_whitelist_digest: [0xd4; 32],
        leaves: (0..leaves)
            .map(|leaf| AggLeaf {
                assumed: match leaf {
                    0 => Vec::new(),
                    _ => (0..assumed).map(|i| entry(leaf - 1, i)).collect(),
                },
                established: (0..established).map(|i| entry(leaf, i)).collect(),
                target: (leaf == leaves - 1).then_some(TargetReport {
                    index: 0,
                    statement_digest: [0xb2; 32],
                }),
                salt: [leaf as u8; 32],
            })
            .collect(),
    }
}

fn agg_cost(args: &[String]) -> ExitCode {
    let n = |s: &String| s.parse::<usize>().expect("a number");
    let (leaves, assumed, established) = (n(&args[0]), n(&args[1]), n(&args[2]));
    let request = made_up_request(leaves, assumed, established);
    let work = request.work();
    let bytes = request.encode();
    let program = compile(&Guest::Agg.elf());
    match emulate(&program, &[bytes]) {
        Ok(run) => {
            println!(
                "leaves {leaves} assumed/leaf {assumed} established/leaf {established} entries {} \
                 bytes_hashed {} request_bytes {} cycles {} chunks {}",
                work.entries(),
                work.bytes_hashed(),
                work.request_bytes,
                run.cycles,
                run.chunks
            );
            ExitCode::SUCCESS
        }
        Err(refused) => {
            println!(
                "refused: exit code {:?}: {}",
                refused.exit_code, refused.message
            );
            ExitCode::from(1)
        }
    }
}
