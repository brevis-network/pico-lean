//! Reads (salt, request, binary export, witness), checks the export, and commits the PublicStatement
//! once, only on success. A failure panics (non-zero exit), or aborts where nanoda calls
//! `process::exit`; either way the run fails and there is no proof.
//! Nothing private is printed by this code.
#![no_main]

use pico_lean_statement::{
    check_any_parsed_export_raw_witness, decode_any_request, parse_export_binary,
};
use pico_sdk::io::{commit_bytes, read_vec};

pico_sdk::entrypoint!(main);

pub fn main() {
    // The salt is read into memory and never committed.
    let salt = read_vec();
    assert_eq!(salt.len(), 32, "salt must be 32 bytes");
    core::hint::black_box(&salt);

    let request = {
        let raw = read_vec();
        decode_any_request(&raw).unwrap_or_else(|e| panic!("{e}"))
    };
    // Parse and immediately drop the raw binary export buffer before reading the witness, so the
    // two large input buffers never coexist in the guest heap and `SimpleAlloc` can reuse the
    // freed large block.
    let (ef, format) = {
        let export = read_vec();
        parse_export_binary(&export).unwrap_or_else(|e| panic!("rejected: {e}"))
    };
    let witness_raw = read_vec();

    match check_any_parsed_export_raw_witness(&request, ef, &format, witness_raw) {
        Ok(statement) => commit_bytes(&statement.encode()),
        Err(e) => panic!("rejected: {e}"),
    }
}
