//! nanoda's `let` typing fixture (`guest/vendor/nanoda_lib/test_resources/InferLet`) through the
//! guest's own check: the `Priv` declarations are private, each theorem of them is a target, and
//! the rest of the export (`Lib`, `Nat` and friends) stands for the public environment.

mod common;

use pico_lean_statement::{build_witness, check_export, GuestRequest};

#[test]
fn let_fixture_checks_in_the_guest() {
    let export = std::fs::read(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../vendor/nanoda_lib/test_resources/InferLet/export"
    ))
    .unwrap();
    std::thread::Builder::new()
        .stack_size(64 << 20)
        .spawn(move || {
            let (tree, whitelist) = common::library(&export, &["Priv"]);
            let w = build_witness(&tree, &export).unwrap();
            for target in [
                "Priv.keptLet",
                "Priv.letBetaDead",
                "Priv.letBetaKept",
                "Priv.lamBeta",
                "Priv.lamBetaKept",
                "Priv.nestedKept",
                "Priv.letInBinderReduces",
                "Priv.natLet",
                "Priv.natLetVar",
                "Priv.projRedexReduces",
                "Priv.letTypeWhnfReduces",
                "Priv.natLetWhnfReduces",
                "Priv.letOfLetReduces",
                "Priv.letUnusedReduces",
            ] {
                let req = GuestRequest {
                    target: target.to_string(),
                    axiom_whitelist: whitelist.clone(),
                    public_env_root: tree.root(),
                };
                check_export(&req, &export, &w).unwrap_or_else(|e| panic!("{target}: {e:?}"));
            }
        })
        .unwrap()
        .join()
        .unwrap();
}
