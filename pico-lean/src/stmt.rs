//! The statement API (`pico-lean-statement`, shared with the guest), under one path.

pub use pico_lean_statement::*;

/// `[u8; 32]` as lowercase hex with a `0x` prefix, the spelling every printed digest uses.
pub fn hex32(b: &[u8; 32]) -> String {
    format!("0x{}", hex::encode(b))
}
