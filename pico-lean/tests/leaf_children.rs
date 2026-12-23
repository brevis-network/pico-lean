//! The two children `pico-lean` starts for a leaf of a split, run as it runs them: the leaf's
//! check under the model of the guest's heap, and the leaf's guest in the emulator.

use std::{
    fs,
    path::Path,
    process::{Command, Output},
};

use pico_lean_statement::{self as stmt, pubenv, GuestRequest, PublicEnvTree};

/// The fixture `Chain` as one leaf, in a directory as the host leaves it for the children: the
/// four input vectors. Its `Lib` part is public, its proof private.
fn chain_leaf(dir: &Path) {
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
    let input = stmt::leaf_input_elements(&[7; 32], &request, &leaf.export, &leaf.witness).unwrap();
    let names = ["salt.bin", "request.bin", "export.bin", "witness.bin"];
    assert_eq!(input.len(), names.len());
    for (name, bytes) in names.iter().zip(&input) {
        fs::write(dir.join(name), bytes).unwrap();
    }
}

fn child(arguments: &[&str], dir: &Path) -> Output {
    let mut child = Command::new(env!("CARGO_BIN_EXE_pico-lean"));
    child.arg(arguments[0]).arg(dir).args(&arguments[1..]);
    child.env_remove("PICO_GPU_MEM").output().unwrap()
}

fn stderr(out: &Output) -> String {
    String::from_utf8_lossy(&out.stderr).into_owned()
}

#[test]
fn the_leaf_check_holds_the_leaf_to_the_guests_heap() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    chain_leaf(dir);

    // The check under a heap far too small for the leaf: the model's own exit, and no result.
    let out = child(&["__leaf-precheck", "4096"], dir);
    assert_eq!(out.status.code(), Some(75), "{}", stderr(&out));
    assert!(!dir.join("record.bin").exists());
    // Without a limit it passes, and leaves the record and the lists.
    let out = child(&["__leaf-precheck", "0"], dir);
    assert!(out.status.success(), "{}", stderr(&out));
    let estimate = String::from_utf8_lossy(&out.stdout).into_owned();
    assert!(estimate.starts_with("heap_peak="), "{estimate}");
    assert_eq!(
        fs::read(dir.join("record.bin")).unwrap().len(),
        stmt::LEAF_RECORD_LEN
    );
    assert!(dir.join("lists.bin").is_file());
    // With the heap that check measured, it still passes; with half of it, it does not.
    let peak: u64 = {
        let field = estimate.split_whitespace().next().unwrap();
        field.strip_prefix("heap_peak=").unwrap().parse().unwrap()
    };
    assert!(peak > 2 * 4096);
    let out = child(&["__leaf-precheck", &peak.to_string()], dir);
    assert!(out.status.success(), "{}", stderr(&out));
    let out = child(&["__leaf-precheck", &(peak / 2).to_string()], dir);
    assert_eq!(out.status.code(), Some(75), "{}", stderr(&out));
}

#[test]
#[cfg_attr(
    not(pico_lean_embedded_elf),
    ignore = "needs the guest ELFs (guest/elf), which this build does not embed"
)]
fn the_leafs_guest_is_held_to_the_record_of_its_native_check() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    chain_leaf(dir);
    let out = child(&["__leaf-precheck", "0"], dir);
    assert!(out.status.success(), "{}", stderr(&out));
    let record = fs::read(dir.join("record.bin")).unwrap();

    // The leaf's guest in the emulator commits that record, and says what the run took.
    let out = child(&["__leaf-emulate", "23", "2"], dir);
    assert!(out.status.success(), "{}", stderr(&out));
    let count = String::from_utf8_lossy(&out.stdout).into_owned();
    assert!(
        count.starts_with("cycles=") && count.contains(" rows="),
        "{count}"
    );
    // Against any other record it fails: the guest is held to the native check, byte for byte.
    let mut other = record.clone();
    *other.last_mut().unwrap() ^= 1;
    fs::write(dir.join("record.bin"), other).unwrap();
    let out = child(&["__leaf-emulate", "23", "2"], dir);
    assert!(!out.status.success());
    assert!(
        stderr(&out).contains("committed other bytes than the record of the native check"),
        "{}",
        stderr(&out)
    );
    assert!(out.stdout.is_empty());
}
