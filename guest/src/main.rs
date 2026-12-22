//! Reads (salt, request, binary export, witness), checks the export, and commits the PublicStatement
//! once, only on success. A failure panics (non-zero exit), or aborts where nanoda calls
//! `process::exit`; either way the run fails and there is no proof.
//! Nothing private is printed by this code.
#![no_main]

use pico_lean_statement::{check_export_binary, decode_request, decode_witness};
use pico_sdk::io::{commit_bytes, read_vec};

pico_sdk::entrypoint!(main);

pub fn main() {
    // The salt is read into memory and never committed.
    let salt = read_vec();
    assert_eq!(salt.len(), 32, "salt must be 32 bytes");
    core::hint::black_box(&salt);

    let request = decode_request(&read_vec()).unwrap_or_else(|e| panic!("{e}"));
    let export = read_vec();
    let witness = decode_witness(&read_vec()).unwrap_or_else(|e| panic!("{e}"));

    match check_export_binary(&request, &export, &witness) {
        Ok(statement) => commit_bytes(&statement.encode()),
        Err(e) => panic!("rejected: {e}"),
    }
}
