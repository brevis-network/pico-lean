//! The aggregator of a proof made in several parts. Reads its request (every leaf's two lists,
//! target report and salt), walks the lists, claims every leaf's record with
//! `verify_pico_proof`, and commits the PublicStatement once, only on success: the fields the
//! single-run guest commits for the same theorem, with the split's checker id in place of the
//! single run's (a leaf seals the theorems it has checked, and the single run does not). A
//! failure panics (non-zero exit), and there is no proof.
//!
//! What this file owes the proof system:
//! - It ends through the SDK: `entrypoint!` and a normal return. The SDK's halt commits the
//!   digest the claims were folded into, and only a proof that carries that digest checks them.
//! - The leaf program's id is the constant `LEAF_ID`, never input: a verifier pins this
//!   program alone.
//! - Every claim is made, once and in order, before the statement is committed.
//! Nothing private is printed by this code.
#![no_main]

mod leaf_id;

use leaf_id::LEAF_ID;
use pico_lean_statement::{
    aggregate, checker_id_split, decode_agg_request, leaf_id_is_canonical, LeafProgram,
};
use pico_sdk::{
    io::{commit_bytes, read_vec},
    verify::verify_pico_proof,
};

pico_sdk::entrypoint!(main);

// A claim reduces each word of the id into the field, so a word at or above the field's order
// would name the same program as its reduced form.
const _: () = assert!(leaf_id_is_canonical(&LEAF_ID));

pub fn main() {
    // The leaf programs this aggregator may claim, one row per checker. The leaf is built from
    // the statement crate this program is built from, so its checker is `checker_id_split()`.
    let programs = [LeafProgram {
        leaf_id: LEAF_ID,
        checker_id: checker_id_split(),
    }];

    let request = decode_agg_request(&read_vec()).unwrap_or_else(|e| panic!("{e}"));

    match aggregate(&programs, &request) {
        Ok(aggregated) => {
            for claim in &aggregated.claims {
                verify_pico_proof(&claim.leaf_id, &claim.record_digest);
            }
            commit_bytes(&aggregated.statement.encode());
        }
        Err(e) => panic!("rejected: {e}"),
    }
}
