//! A leaf of a proof made in several parts. Reads (salt, request, binary export, leaf witness),
//! checks the segment of the private declarations this leaf establishes, and commits the leaf
//! record once, only on success. A failure panics (non-zero exit), or aborts where nanoda calls
//! `process::exit`; either way the run fails and there is no proof.
//!
//! The leaf claims no other proof: it never calls `verify_pico_proof`, and the aggregator's
//! claim of a leaf holds only for a run that deferred nothing.
//! Nothing private is printed by this code.
#![no_main]

use pico_lean_statement::{check_parsed_leaf_raw_witness, decode_request, parse_export_binary};
use pico_sdk::io::{commit_bytes, read_vec};

pico_sdk::entrypoint!(main);

pub fn main() {
    // The salt goes into the record, so that a guess of the record cannot be tested against
    // what the final proof shows of it.
    let salt: [u8; 32] = read_vec()
        .try_into()
        .unwrap_or_else(|_| panic!("salt must be 32 bytes"));

    let request = {
        let raw = read_vec();
        decode_request(&raw).unwrap_or_else(|e| panic!("{e}"))
    };
    // Parse and immediately drop the raw binary export buffer before reading the leaf witness, so
    // the two large buffers never coexist in the leaf guest's heap and `SimpleAlloc` can reuse
    // the freed block.
    let (ef, format) = {
        let export = read_vec();
        parse_export_binary(&export).unwrap_or_else(|e| panic!("rejected: {e}"))
    };
    let witness_raw = read_vec();

    match check_parsed_leaf_raw_witness(&request, ef, &format, witness_raw, &salt) {
        Ok(record) => commit_bytes(&record.encode()),
        Err(e) => panic!("rejected: {e}"),
    }
}
