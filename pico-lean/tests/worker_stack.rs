//! The workers of rayon's pool have the stack `pico-lean` gives them, not the one the
//! environment names: the real binary, on key generation, with `RUST_MIN_STACK` set small.

use std::process::Command;

/// Key generation for a program id nests on the workers' stacks. On workers of 256 KiB, which
/// is what they got from `RUST_MIN_STACK` while the pool took its stack from the environment,
/// this run aborted with "has overflowed its stack" more often than not.
#[test]
fn key_generation_does_not_depend_on_rust_min_stack() {
    let agg = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../guest/elf/pico-lean-agg.elf"
    );
    let run = |stack: Option<&str>| {
        let mut vkey = Command::new(env!("CARGO_BIN_EXE_pico-lean"));
        vkey.args(["vkey", "--elf", agg])
            .env_remove("RUST_MIN_STACK");
        if let Some(stack) = stack {
            vkey.env("RUST_MIN_STACK", stack);
        }
        let out = vkey.output().unwrap();
        assert!(out.status.success(), "RUST_MIN_STACK={stack:?}: {out:?}");
        String::from_utf8(out.stdout).unwrap()
    };
    let id = run(None);
    assert!(id.starts_with("0x") && id.trim().len() == 66, "{id}");
    for _ in 0..3 {
        assert_eq!(run(Some("262144")), id);
    }
}
