//! The `both` guest: reads (salt, request, binary export, witness) as the default guest does,
//! and commits the PublicStatement only if con-ron and nanoda both accept every private
//! declaration. A failure panics (non-zero exit), or aborts where nanoda calls `process::exit`;
//! either way the run fails and there is no proof.
//! A refusal prints con-ron's message, which can name private declarations; the host keeps the
//! guest's output in a private log.
#![no_main]

use pico_lean_conron::check_export_binary_both;
use pico_lean_statement::{decode_request, decode_witness};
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

    match check_export_binary_both(&request, &export, &witness) {
        Ok(statement) => commit_bytes(&statement.encode()),
        Err(e) => panic!("rejected: {e}"),
    }
}
