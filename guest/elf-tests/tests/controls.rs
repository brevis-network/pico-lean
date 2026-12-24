//! Controls: the checks of the other tests, on aggregators that are wrong.
//!
//! Each control is the committed aggregator ELF with a few instructions overwritten, so that it
//! can commit its statement and halt without committing the digest of its claims, or so that
//! its code no longer shows that it cannot. A proof of such a program would be accepted by a
//! verifier who pinned its id, with the claims in no proof at all: the verifier of the final
//! proof checks the program id and the committed statement, and nothing of the claims. What
//! stands against it is that the pinned aggregator is not such a program, which is what
//! [`Text::halt`] reads from the ELF. Here that check refuses every control, and the emulator
//! shows that the first two do run to a successful halt with the honest statement.

mod common;

use common::*;
use pico_lean_elf_tests::{
    compile, emulate, fold_claims,
    host::{aggregate_native, salt_of, Case},
    text::{encode, patch, syscall, Text},
    Guest,
};
use pico_lean_statement::LeafChecked;

struct Sites {
    commits: Vec<u64>,
    deferred: Vec<u64>,
    halt: u64,
    /// The instruction that loads the code of `HALT`.
    halt_load: u64,
    data_start: u64,
}

fn sites(elf: &[u8]) -> Sites {
    let text = Text::read(elf);
    let syscalls = text.syscalls().unwrap();
    let pcs = |code: u32| syscalls[&code].iter().map(|e| e.pc).collect::<Vec<u64>>();
    let halt = pcs(syscall::HALT)[0];
    Sites {
        commits: pcs(syscall::COMMIT),
        deferred: pcs(syscall::COMMIT_DEFERRED_PROOFS),
        halt,
        halt_load: text.code_load_before(halt),
        data_start: text.data_start(),
    }
}

fn refused(elf: &[u8], why: &str) {
    match Text::read(elf).halt() {
        Ok(_) => panic!("the halt check accepts a control it must refuse ({why})"),
        Err(e) => {
            assert!(e.contains(why), "refused, but for another reason: {e}");
            eprintln!("refused: {e}");
        }
    }
}

/// The committed aggregator passes; this is what the controls differ from.
fn honest() -> Vec<u8> {
    let elf = Guest::Agg.elf();
    Text::read(&elf)
        .halt()
        .expect("the committed aggregator passes");
    elf
}

/// A request the honest aggregator accepts, with the digest of the claims it makes.
fn honest_request() -> (Vec<u8>, Vec<u8>, [u32; 8]) {
    let case = Case::fixture("Chain", "Priv.target");
    let leaves: Vec<LeafChecked> = case
        .ranges(&[7])
        .iter()
        .map(|units| {
            case.leaf_native(&case.leaf(units), &salt_of(units))
                .unwrap()
        })
        .collect();
    let request = case.agg_request(&leaves);
    let native = aggregate_native(elfs().leaf_id, &request).unwrap();
    (
        request.encode(),
        native.statement.encode(),
        fold_claims(&native.claims),
    )
}

/// The aggregator without its eight `COMMIT_DEFERRED_PROOFS` ecalls: it commits the statement
/// and halts with a zero digest of claims.
#[test]
fn an_aggregator_that_never_commits_its_claims() {
    let mut elf = honest();
    for pc in sites(&elf).deferred {
        patch(&mut elf, pc, encode::NOP);
    }
    refused(&elf, "8 COMMIT, 0 COMMIT_DEFERRED_PROOFS and 1 HALT");

    // It is a program that runs: the honest statement, a successful halt, and no claim.
    let (request, statement, chain) = honest_request();
    let honest_run = emulate(&elfs().agg, std::slice::from_ref(&request)).unwrap();
    assert_eq!(
        (&honest_run.committed, honest_run.deferred_digest),
        (&statement, chain)
    );
    let run = emulate(&compile(&elf), &[request]).expect("the control halts with exit code 0");
    assert_eq!(
        run.committed, statement,
        "the control commits the honest statement"
    );
    assert_eq!(run.deferred_digest, [0; 8], "and no digest of its claims");
    assert_ne!(chain, [0; 8]);
}

/// The aggregator with a jump from the last `COMMIT` to the halt: every ecall is still there,
/// eight, eight and one, but a run never reaches the second eight.
#[test]
fn an_aggregator_that_jumps_over_its_claims() {
    let mut elf = honest();
    let s = sites(&elf);
    let from = s.commits[7] + 4;
    patch(
        &mut elf,
        from,
        encode::jump(s.halt_load as i64 - from as i64),
    );
    refused(&elf, "inside the run of commits");

    let (request, statement, _) = honest_request();
    let run = emulate(&compile(&elf), &[request]).expect("the control halts with exit code 0");
    assert_eq!(
        run.committed, statement,
        "the control commits the honest statement"
    );
    assert_eq!(run.deferred_digest, [0; 8], "and no digest of its claims");
}

/// The aggregator with one of the eight words left out.
#[test]
fn an_aggregator_that_commits_seven_words_of_its_claims() {
    let mut elf = honest();
    let fourth = sites(&elf).deferred[3];
    patch(&mut elf, fourth, encode::NOP);
    refused(&elf, "8 COMMIT, 7 COMMIT_DEFERRED_PROOFS and 1 HALT");
}

/// Code elsewhere that jumps into the run, past the commits of the claims: here from the
/// instruction after the halt.
#[test]
fn an_aggregator_with_a_jump_into_the_run() {
    let mut elf = honest();
    let s = sites(&elf);
    let from = s.halt + 4;
    patch(
        &mut elf,
        from,
        encode::jump(s.halt_load as i64 - from as i64),
    );
    refused(&elf, "inside the run of commits");
}

/// A second `HALT` ecall, outside the SDK's run.
#[test]
fn an_aggregator_with_a_second_halt() {
    let mut elf = honest();
    let s = sites(&elf);
    patch(&mut elf, s.halt + 4, encode::li_t0(syscall::HALT));
    patch(&mut elf, s.halt + 8, encode::ECALL);
    refused(&elf, "8 COMMIT, 8 COMMIT_DEFERRED_PROOFS and 2 HALT");
}

/// A second run of `COMMIT` ecalls: a program that could commit another output.
#[test]
fn an_aggregator_with_a_ninth_commit() {
    let mut elf = honest();
    let s = sites(&elf);
    patch(&mut elf, s.halt + 4, encode::li_t0(syscall::COMMIT));
    patch(&mut elf, s.halt + 8, encode::ECALL);
    refused(&elf, "9 COMMIT, 8 COMMIT_DEFERRED_PROOFS and 1 HALT");
}

/// The address of the halt in the data, as an entry of a table of jump targets would be.
#[test]
fn an_aggregator_with_the_address_of_the_halt_in_its_data() {
    let mut elf = honest();
    let s = sites(&elf);
    patch(&mut elf, s.data_start, s.halt_load as u32);
    refused(&elf, "of the initial data");
}

/// An ecall whose syscall is not a constant of the code could be any syscall.
#[test]
fn an_aggregator_with_an_ecall_of_unknown_code() {
    let mut elf = honest();
    let s = sites(&elf);
    // `mv t0, a0` in place of `li t0, HALT`.
    patch(&mut elf, s.halt_load, 10 << 15 | 5 << 7 | 0x13);
    refused(&elf, "not a constant");
}
