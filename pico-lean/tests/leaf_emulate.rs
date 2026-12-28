//! The child that runs a leaf's guest in the emulator, as `pico-lean` starts it for every leaf
//! of a split: it emulates for the memory tier `PICO_GPU_MEM` names, and its count says which.

use std::{fs, process::Command};

use pico_lean_statement::{self as stmt, pubenv, GuestRequest, PublicEnvTree};

#[test]
#[cfg_attr(
    not(pico_lean_embedded_elf),
    ignore = "needs the guest ELFs (guest/elf), which this build does not embed"
)]
fn the_child_counts_for_the_tier_it_is_told() {
    // The fixture `Chain` as one leaf: its `Lib` part public, its proof private.
    let export = fs::read(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../guest/statement/tests/split/Chain.ndjson"
    ))
    .unwrap();
    let env = pubenv::build_public_env_with(&export, None, false).unwrap();
    let public = env.tree.leaves().iter();
    let public = public.filter(|leaf| !leaf.name.split('.').any(|part| part == "Priv"));
    let tree = PublicEnvTree::new(public.cloned().collect()).unwrap();
    let guest = pubenv::prune_for_guest(&export, &tree).unwrap();
    let units = pubenv::private_units(&guest.export, &tree).unwrap().len();
    let leaf = pubenv::prune_for_leaf(&guest.export, &tree, 0..units).unwrap();
    let request = GuestRequest {
        target: "Priv.target".into(),
        axiom_whitelist: env.whitelist,
        public_env_root: tree.root(),
    };
    let salt = [7u8; 32];
    let input = stmt::leaf_input_elements(&salt, &request, &leaf.export, &leaf.witness).unwrap();
    assert_eq!(input.len(), 4);
    // The record the guest must commit is the native check's.
    let record = {
        let (export, witness) = (input[2].clone(), input[3].clone());
        let check = move || {
            let witness = stmt::decode_leaf_witness(&witness).unwrap();
            let checked = stmt::check_leaf(&request, &export, &witness, &salt).unwrap();
            checked.record.encode().to_vec()
        };
        let thread = std::thread::Builder::new().stack_size(256 << 20);
        thread.spawn(check).unwrap().join().unwrap()
    };
    let dir = tempfile::tempdir().unwrap();
    let names = ["salt.bin", "request.bin", "export.bin", "witness.bin"];
    for (name, bytes) in names.iter().zip(&input) {
        fs::write(dir.path().join(name), bytes).unwrap();
    }
    fs::write(dir.path().join("record.bin"), record).unwrap();

    // The line the child prints, with `PICO_GPU_MEM` as given.
    let count = |tier: Option<&str>| {
        let mut child = Command::new(env!("CARGO_BIN_EXE_pico-lean"));
        child
            .arg("__leaf-emulate")
            .arg(dir.path())
            .args(["23", "2"]);
        child.env_remove("PICO_GPU_MEM");
        if let Some(tier) = tier {
            child.env("PICO_GPU_MEM", tier);
        }
        let out = child.output().unwrap();
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success(), "{stderr}");
        String::from_utf8(out.stdout).unwrap().trim().to_string()
    };
    let (unset, large, small) = (count(None), count(Some("32gb")), count(Some("24gb")));
    // Without the variable, the 32 GB tier; with it, the tier it names.
    assert!(
        unset.starts_with("cycles=") && unset.ends_with(" gpu_mem=32"),
        "{unset}"
    );
    assert_eq!(large, unset);
    assert!(small.ends_with(" gpu_mem=24"), "{small}");
    // The guest's run is the same; only the cut of its precompile records can differ.
    let run = |line: &str| line.split(" rows=").next().unwrap().to_string();
    assert_eq!(run(&small), run(&large));

    // With `--stop-over 1`, an overflowing multi-chunk/multi-record run aborts early and marks
    // `stopped_over=true` without failing on incomplete committed bytes.
    let stopped = Command::new(env!("CARGO_BIN_EXE_pico-lean"))
        .arg("__leaf-emulate")
        .arg(dir.path())
        .args(["18", "2", "--stop-over", "1"])
        .output()
        .unwrap();
    let stopped_err = String::from_utf8_lossy(&stopped.stderr);
    assert!(stopped.status.success(), "{stopped_err}");
    let stopped_line = String::from_utf8(stopped.stdout).unwrap();
    assert!(
        stopped_line.trim().ends_with(" stopped_over=true"),
        "{stopped_line}"
    );
}
