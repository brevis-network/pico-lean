//! The two checker identities: what each is the hash of, that the leaf's sealing setting is part
//! of the split checker's, and that the single run's is not the split checker's.

use pico_lean_statement::{
    checker_id, checker_id_split, checker_id_split_with, split_context, LeafOptions, GUEST_VERSION,
    LEAF_SEALS_CHECKED_THEOREMS, NANODA_COMMIT, NANODA_PATCH, SPLIT_VERSION,
};
use sha2::{Digest, Sha256};

/// A leaf that treats a theorem as an axiom once it is checked, or one that does not, is another
/// checker, with another identity; and neither is the single run's. So a statement, and a leaf's
/// context and record, made under one are never those made under another.
#[test]
fn the_sealing_setting_and_the_single_run_have_different_identities() {
    let ids = [
        checker_id(),
        checker_id_split_with(false),
        checker_id_split_with(true),
    ];
    let contexts = ids.map(|id| split_context(&id, &[0xc3; 32], &[0xd4; 32]));
    for i in 0..3 {
        for j in 0..i {
            assert_ne!(ids[i], ids[j], "{i} and {j}");
            assert_ne!(contexts[i], contexts[j]);
        }
    }
}

/// The split identity of this build is the one of its setting, and it is what the leaf guest's
/// options carry with the setting.
#[test]
fn the_split_checker_id_of_this_build_is_that_of_its_setting() {
    assert_eq!(
        checker_id_split(),
        checker_id_split_with(LEAF_SEALS_CHECKED_THEOREMS)
    );
    let options = LeafOptions::default();
    assert_eq!(options.checker_id, checker_id_split());
    assert_eq!(options.seal_checked_theorems, LEAF_SEALS_CHECKED_THEOREMS);
}

/// The bytes that are hashed, written out here a second time.
#[test]
fn the_checker_ids_are_the_hashes_of_their_parts() {
    let mut h = Sha256::new();
    h.update(b"pico-lean/checker/v1\0");
    h.update(NANODA_COMMIT);
    h.update([0]);
    h.update(NANODA_PATCH);
    h.update([0]);
    h.update(GUEST_VERSION);
    let want: [u8; 32] = h.finalize().into();
    assert_eq!(checker_id(), want);
    for leaf in [false, true] {
        let mut h = Sha256::new();
        h.update(b"pico-lean/checker/split/v1\0");
        h.update(NANODA_COMMIT);
        h.update([0]);
        h.update(NANODA_PATCH);
        h.update([0]);
        h.update(SPLIT_VERSION);
        h.update([0, leaf as u8]);
        let want: [u8; 32] = h.finalize().into();
        assert_eq!(checker_id_split_with(leaf), want);
    }
    assert!(![NANODA_COMMIT, NANODA_PATCH, GUEST_VERSION, SPLIT_VERSION]
        .iter()
        .any(|part| part.contains('\0')));
}
