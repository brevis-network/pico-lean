//! The checker identity: what it is the hash of, and that it covers the settings which change
//! the proofs a checker accepts.

use pico_lean_statement::{
    checker_id, checker_id_with, split_context, LeafOptions, GUEST_VERSION,
    LEAF_SEALS_CHECKED_THEOREMS, NANODA_COMMIT, NANODA_PATCH, UNSPLIT_SEALS_CHECKED_THEOREMS,
};
use sha2::{Digest, Sha256};

const SETTINGS: [(bool, bool); 4] = [(false, false), (false, true), (true, false), (true, true)];

/// A theorem treated as an axiom once it is checked, or not: each of the four settings of the
/// single run and the leaf is another checker, with another identity. So a statement, and a
/// leaf's context and record, made under one setting are never those made under another.
#[test]
fn the_sealing_settings_are_part_of_the_checker_id() {
    let ids = SETTINGS.map(|(unsplit, leaf)| checker_id_with(unsplit, leaf));
    let contexts = ids.map(|id| split_context(&id, &[0xc3; 32], &[0xd4; 32]));
    for i in 0..4 {
        for j in 0..i {
            assert_ne!(ids[i], ids[j], "{:?} and {:?}", SETTINGS[i], SETTINGS[j]);
            assert_ne!(contexts[i], contexts[j]);
        }
    }
}

/// The identity of this build is the one of its two constants, and it is what the leaf guest's
/// options carry with the leaf's constant.
#[test]
fn the_checker_id_of_this_build_is_that_of_its_settings() {
    assert_eq!(
        checker_id(),
        checker_id_with(UNSPLIT_SEALS_CHECKED_THEOREMS, LEAF_SEALS_CHECKED_THEOREMS)
    );
    let options = LeafOptions::default();
    assert_eq!(options.checker_id, checker_id());
    assert_eq!(options.seal_checked_theorems, LEAF_SEALS_CHECKED_THEOREMS);
}

/// The bytes that are hashed, written out here a second time.
#[test]
fn the_checker_id_is_the_hash_of_its_parts() {
    for (unsplit, leaf) in SETTINGS {
        let mut h = Sha256::new();
        h.update(b"pico-lean/checker/v2\0");
        h.update(NANODA_COMMIT);
        h.update([0]);
        h.update(NANODA_PATCH);
        h.update([0]);
        h.update(GUEST_VERSION);
        h.update([0, unsplit as u8, leaf as u8]);
        let want: [u8; 32] = h.finalize().into();
        assert_eq!(checker_id_with(unsplit, leaf), want);
    }
    assert!(![NANODA_COMMIT, NANODA_PATCH, GUEST_VERSION]
        .iter()
        .any(|part| part.contains('\0')));
}
