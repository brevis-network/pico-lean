//! What can be read from each committed ELF without running it: where it commits and halts,
//! which syscalls it can make, and that its arithmetic is checked.

use std::collections::BTreeSet;

use pico_lean_elf_tests::{
    text::{syscall, Text},
    Guest,
};

/// A guest's claims of other proofs are checked only in a proof that carries the digest the
/// claims were folded into, and the SDK's halt is what commits it. A program with a second
/// way to commit its output and halt would prove with its claims unchecked, and the verifier
/// of the final proof could not tell. So each ELF, the aggregator above all, is held to the
/// one shape described at [`Text::halt`].
#[test]
fn each_elf_commits_and_halts_only_through_the_sdk_halt() {
    for guest in Guest::ALL {
        let text = Text::read(&guest.elf());
        let halt = text
            .halt()
            .unwrap_or_else(|e| panic!("{}: {e}", guest.file_name()));
        eprintln!(
            "{}: 8 COMMIT, 8 COMMIT_DEFERRED_PROOFS and 1 HALT ecall, {:#x} to {:#x}, in {}; \
             {} branch(es) out of the run: {:x?}",
            guest.file_name(),
            halt.first_commit,
            halt.halt,
            halt.function,
            halt.branches_out.len(),
            halt.branches_out
        );
        // A branch out of the run goes forward, past the halt: to a panic of the SDK.
        for (from, to) in &halt.branches_out {
            assert!(
                to > &halt.halt,
                "{}: the branch at {from:#x}",
                guest.file_name()
            );
        }
    }
}

/// The syscalls each program can make at all. A leaf and the single-run guest cannot claim a
/// proof; the aggregator claims in one place, the SDK's `verify_pico_proof`.
#[test]
fn each_elf_makes_only_the_syscalls_of_its_job() {
    use syscall::*;
    let io = [
        HALT,
        WRITE,
        COMMIT,
        COMMIT_DEFERRED_PROOFS,
        HINT_LEN,
        HINT_READ,
        MEMCPY,
        MEMSET,
    ];
    let sha = [SHA_EXTEND, SHA_COMPRESS];
    for guest in Guest::ALL {
        let text = Text::read(&guest.elf());
        let syscalls = text
            .syscalls()
            .unwrap_or_else(|e| panic!("{}: {e}", guest.file_name()));
        let found: BTreeSet<u32> = syscalls.keys().copied().collect();
        let mut want: BTreeSet<u32> = io.iter().chain(&sha).copied().collect();
        if guest == Guest::Agg {
            want.insert(VERIFY_PICO_PROOF);
        }
        assert_eq!(found, want, "{}", guest.file_name());

        let claims = syscalls
            .get(&VERIFY_PICO_PROOF)
            .cloned()
            .unwrap_or_default();
        if guest == Guest::Agg {
            assert_eq!(claims.len(), 1, "one place where the aggregator claims");
            let function = text.function_at(claims[0].pc).expect("a function");
            assert_eq!(function.name, "syscall_verify_pico_proof");
        }
        eprintln!(
            "{}: {}",
            guest.file_name(),
            syscalls
                .iter()
                .map(|(code, sites)| format!("{code:#x} x{}", sites.len()))
                .collect::<Vec<_>>()
                .join(", ")
        );
    }
}

/// The guest workspace's profile has `overflow-checks = true`: nanoda counts loose bound
/// variables in `u16`, and an overflow must panic, never wrap. The native tests run under the
/// host's profile, so this is read from the ELFs: each links the panic of an overflowing
/// addition, and the code that checks declarations calls it.
#[test]
fn each_elf_is_built_with_overflow_checks() {
    for guest in Guest::ALL {
        let text = Text::read(&guest.elf());
        let panics = text.functions_named("panic_const_add_overflow");
        assert_eq!(panics.len(), 1, "{}: {panics:?}", guest.file_name());
        let callers = text.callers_of(panics[0]);
        let from = |part: &str| callers.iter().filter(|f| f.name.contains(part)).count();
        eprintln!(
            "{}: {} function(s) call the overflow panic: {} of nanoda, {} of the statement crate",
            guest.file_name(),
            callers.len(),
            from("nanoda_lib"),
            from("pico_lean_statement")
        );
        match guest {
            Guest::Single | Guest::Both | Guest::Leaf => assert!(from("nanoda_lib") > 0),
            Guest::Agg => assert!(from("pico_lean_statement") > 0),
        }
    }
}

/// The memory layout every ELF is linked with: the heap from the end of the image to Pico's
/// fixed end of the heap, the stack above it.
#[test]
fn each_elf_has_the_layout_of_the_linker_script() {
    for guest in Guest::ALL {
        let text = Text::read(&guest.elf());
        let symbol = |name: &str| text.symbol(name).unwrap_or_else(|| panic!("no {name}"));
        let (heap_start, heap_end) = (symbol("_heap_start"), symbol("_heap_end"));
        assert_eq!(heap_end, 0x777f_0000, "{}", guest.file_name());
        assert_eq!(symbol("_stack_top"), 0x7800_0000, "{}", guest.file_name());
        // The heap starts where the image ends, which is how `pico-lean` sizes a guest's heap.
        assert_eq!(heap_start, text.image_end().next_multiple_of(16));
        // An image of a few MiB: below 4 for the programs with one checker, below 5 for the
        // guest that holds both.
        let most = if guest == Guest::Both {
            0x50_0000
        } else {
            0x40_0000
        };
        assert!(heap_start < most, "{}: {heap_start:#x}", guest.file_name());
        eprintln!(
            "{}: heap {heap_start:#x} to {heap_end:#x}, {} MiB",
            guest.file_name(),
            (heap_end - heap_start) >> 20
        );
    }
}
