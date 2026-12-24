//! The aggregator's source and the committed leaf ELF name the same leaf program.

use pico_lean_elf_tests::{id_hex, program_id, sha256, Guest, LEAF_ID};
use pico_lean_statement::leaf_id_is_canonical;

/// `guest/agg/src/leaf_id.rs` holds the program id of `guest/elf/pico-lean-leaf.elf`, word for
/// word. With the reproducible build (`guest/build-elfs.sh --check`) this ties the constant
/// inside the committed aggregator ELF to the committed leaf ELF; `emulated.rs` shows the same
/// on the aggregator ELF itself, from the digest of the claims it commits.
#[test]
fn the_aggregator_source_holds_the_id_of_the_committed_leaf() {
    let leaf = program_id(&Guest::Leaf.elf());
    assert_eq!(
        LEAF_ID,
        leaf,
        "guest/agg/src/leaf_id.rs holds {}, the leaf ELF is {}: run guest/build-elfs.sh",
        id_hex(&LEAF_ID),
        id_hex(&leaf)
    );
    assert!(leaf_id_is_canonical(&LEAF_ID));
}

/// The three programs are three programs.
#[test]
fn the_three_ids_differ() {
    let ids: Vec<[u32; 8]> = Guest::ALL.iter().map(|g| program_id(&g.elf())).collect();
    for (guest, id) in Guest::ALL.iter().zip(&ids) {
        eprintln!(
            "{}  {}  sha256 {}",
            id_hex(id),
            guest.file_name(),
            hex::encode(sha256(&guest.elf()))
        );
    }
    assert!(ids[0] != ids[1] && ids[0] != ids[2] && ids[1] != ids[2]);
}
