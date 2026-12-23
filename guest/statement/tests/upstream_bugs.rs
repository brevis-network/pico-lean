//! Open issues of nanoda_lib (github.com/ammkrn/nanoda_lib) that accept inductive blocks Lean's
//! kernel refuses (nanoda_lib#100, nanoda_lib#95) or loop on them (nanoda_lib#101). Every declaration is private here, so each
//! block reaches the guest policy.

use pico_lean_statement::{build_witness, check_export, Error, GuestRequest, PublicEnvTree};

fn run(file: &str, target: &str) -> Result<(), Error> {
    let export = std::fs::read(format!(
        "{}/tests/upstream/{file}",
        env!("CARGO_MANIFEST_DIR")
    ))
    .unwrap();
    let tree = PublicEnvTree::new(Vec::new()).unwrap();
    let w = build_witness(&tree, &export)?;
    let req = GuestRequest {
        target: target.into(),
        axiom_whitelist: vec![],
        public_env_root: tree.root(),
        verifier_challenge: [0; 32],
    };
    std::thread::Builder::new()
        .stack_size(64 << 20)
        .spawn(move || check_export(&req, &export, &w).map(|_| ()))
        .unwrap()
        .join()
        .unwrap()
}

fn assert_refused(file: &str, target: &str) {
    match run(file, target) {
        Err(Error::Policy(m)) => assert!(m.contains("staged form"), "{file}: {m}"),
        other => panic!("{file}: expected a staging refusal, got {other:?}"),
    }
}

#[test]
fn inductive_inductive_block_is_refused() {
    assert_refused("inductive_inductive_100.ndjson", "Evil.t100");
}

#[test]
fn constructor_at_imax_level_is_refused() {
    assert_refused("ctor_level_imax_95.ndjson", "Evil.t95");
}

#[test]
fn self_nested_block_is_refused_before_nanoda() {
    assert_refused("self_nested_101.ndjson", "Evil.t101");
}

#[test]
fn ordinary_universe_polymorphic_block_passes() {
    run("ctor_level_ok_95.ndjson", "Evil.t95").unwrap();
}

/// Rule 2 branches with no upstream fixture: the valid block from `ctor_level_ok_95` with its
/// constructor type swapped for one that mentions the block's own constructor, or projects out of
/// the block type. The staging check runs before nanoda, so the recursor need not fit.
fn with_ctor_type(extra: &[&str], ctor_type: usize) -> Vec<u8> {
    let src = std::fs::read_to_string(format!(
        "{}/tests/upstream/ctor_level_ok_95.ndjson",
        env!("CARGO_MANIFEST_DIR")
    ))
    .unwrap();
    let mut lines: Vec<String> = src.lines().map(String::from).collect();
    // Expression ids must be contiguous, so the block moves after the last expression and the
    // extra expressions (numbered from 46) go just before it.
    let at = lines
        .iter()
        .position(|l| l.starts_with(r#"{"inductive":{"ctors":[{"cidx":0,"induct":2,"#))
        .unwrap();
    let block = lines.remove(at);
    let swapped = block.replacen(
        r#""type":8}],"recs""#,
        &format!(r#""type":{ctor_type}}}],"recs""#),
        1,
    );
    assert!(ctor_type == 8 || swapped != block);
    let last_expr = lines.iter().rposition(|l| l.contains(r#""ie":"#)).unwrap();
    let mut tail: Vec<String> = extra.iter().map(|e| e.to_string()).collect();
    tail.push(swapped);
    lines.splice(last_expr + 1..last_expr + 1, tail);
    (lines.join("\n") + "\n").into_bytes()
}

fn run_bytes(export: Vec<u8>, target: &str) -> Result<(), Error> {
    let tree = PublicEnvTree::new(Vec::new()).unwrap();
    let w = build_witness(&tree, &export)?;
    let req = GuestRequest {
        target: target.into(),
        axiom_whitelist: vec![],
        public_env_root: tree.root(),
        verifier_challenge: [0; 32],
    };
    std::thread::Builder::new()
        .stack_size(64 << 20)
        .spawn(move || check_export(&req, &export, &w).map(|_| ()))
        .unwrap()
        .join()
        .unwrap()
}

fn assert_refused_with(export: Vec<u8>, needle: &str) {
    match run_bytes(export, "Evil.t95") {
        Err(Error::Policy(m)) => assert!(m.contains("staged form") && m.contains(needle), "{m}"),
        other => panic!("expected a staging refusal, got {other:?}"),
    }
}

#[test]
fn constructor_mentioning_a_block_constructor_is_refused() {
    // {α : Sort u} → (a : @Evil.Foo.mk.{u}) → Evil.Foo α
    let e = with_ctor_type(
        &[
            r#"{"forallE":{"binderInfo":"default","body":6,"name":10,"type":12},"ie":46}"#,
            r#"{"forallE":{"binderInfo":"implicit","body":46,"name":4,"type":0},"ie":47}"#,
        ],
        47,
    );
    assert_refused_with(e, "constructor or recursor");
}

#[test]
fn constructor_projecting_out_of_a_block_type_is_refused() {
    // {α : Sort u} → (a : (#0).(Evil.Foo.1)) → Evil.Foo α
    let e = with_ctor_type(
        &[
            r#"{"ie":46,"proj":{"idx":0,"struct":3,"typeName":2}}"#,
            r#"{"forallE":{"binderInfo":"default","body":6,"name":10,"type":46},"ie":47}"#,
            r#"{"forallE":{"binderInfo":"implicit","body":47,"name":4,"type":0},"ie":48}"#,
        ],
        48,
    );
    assert_refused_with(e, "projection");
}

#[test]
fn swapping_in_the_original_constructor_type_still_passes() {
    // Control for the two tests above: the rewrite itself does not break the block.
    run_bytes(with_ctor_type(&[], 8), "Evil.t95").unwrap();
}

/// The nanoda_lib#101 shape hidden in a β-redex or a `let` is refused before nanoda; block-free
/// ones (Lean's `Std.Packages.*Args` structures have such `let`s) pass the staging check.
#[test]
fn constructor_type_with_a_beta_redex_is_refused() {
    // {α : Sort u} → (a : (fun x => x) (Evil.Foo α)) → Evil.Foo α
    let e = with_ctor_type(
        &[
            r#"{"ie":46,"lam":{"binderInfo":"default","body":3,"name":10,"type":1}}"#,
            r#"{"app":{"arg":9,"fn":46},"ie":47}"#,
            r#"{"forallE":{"binderInfo":"default","body":6,"name":10,"type":47},"ie":48}"#,
            r#"{"forallE":{"binderInfo":"implicit","body":48,"name":4,"type":0},"ie":49}"#,
        ],
        49,
    );
    assert_refused_with(e, "beta-redex over the block");
}

#[test]
fn constructor_type_with_a_let_is_refused() {
    // {α : Sort u} → (a : let x := Evil.Foo α; Evil.Foo α) → Evil.Foo α
    let e = with_ctor_type(
        &[
            r#"{"ie":46,"letE":{"body":6,"name":10,"nondep":false,"type":1,"value":9}}"#,
            r#"{"forallE":{"binderInfo":"default","body":6,"name":10,"type":46},"ie":47}"#,
            r#"{"forallE":{"binderInfo":"implicit","body":47,"name":4,"type":0},"ie":48}"#,
        ],
        48,
    );
    assert_refused_with(e, "let over the block");
}

/// R2 N3: a constructor whose universe parameters differ from its block's is refused.
#[test]
fn constructor_with_other_universe_parameters_is_refused() {
    let src = std::fs::read_to_string(format!(
        "{}/tests/upstream/ctor_level_ok_95.ndjson",
        env!("CARGO_MANIFEST_DIR")
    ))
    .unwrap();
    for (from, to) in [
        (
            r#""levelParams":[3],"name":5"#,
            r#""levelParams":[12],"name":5"#,
        ),
        // A recursor keeps the block's parameters after its motive universe.
        (
            r#""levelParams":[12,3],"name":11"#,
            r#""levelParams":[3,12],"name":11"#,
        ),
    ] {
        let e = src.replacen(from, to, 1);
        assert_ne!(e, src);
        assert_refused_with(e.into_bytes(), "universe parameters differ");
    }
}

/// C06: targets whose names need `«»` resolve; the unescaped spelling names something else.
#[test]
fn escaped_target_names_resolve() {
    let src = std::fs::read_to_string(format!(
        "{}/tests/upstream/ctor_level_ok_95.ndjson",
        env!("CARGO_MANIFEST_DIR")
    ))
    .unwrap();
    for (ns, thm, target, plain) in [
        ("a.b", "c", "«a.b».c", "a.b.c"),
        ("123", "foo", "«123».foo", "123.foo"),
    ] {
        let e = src
            .replacen(
                r#"{"in":1,"str":{"pre":0,"str":"Evil"}}"#,
                &format!(r#"{{"in":1,"str":{{"pre":0,"str":"{ns}"}}}}"#),
                1,
            )
            .replacen(
                r#"{"in":21,"str":{"pre":1,"str":"t95"}}"#,
                &format!(r#"{{"in":21,"str":{{"pre":1,"str":"{thm}"}}}}"#),
                1,
            );
        assert_ne!(e, src);
        run_bytes(e.clone().into_bytes(), target).unwrap();
        match run_bytes(e.into_bytes(), plain) {
            Err(Error::Policy(m)) => assert!(m.contains("target not found"), "{plain}: {m}"),
            other => panic!("{plain}: expected target not found, got {other:?}"),
        }
    }
}

fn staging_only(export: Vec<u8>) -> Result<(), Error> {
    use pico_lean_statement::canon::{parse_export, Analysis};
    let ef = parse_export(&export)?;
    let a = Analysis::new(&ef)?;
    let public = vec![false; a.keys.len()];
    pico_lean_statement::checker::check_block_staging(&ef, &a, &public)
}

#[test]
fn block_free_let_and_beta_redex_pass_staging() {
    // {α : Sort u} → (a : let x := α; α) → Evil.Foo α
    let with_let = with_ctor_type(
        &[
            r#"{"ie":46,"letE":{"body":5,"name":10,"nondep":false,"type":0,"value":3}}"#,
            r#"{"forallE":{"binderInfo":"default","body":6,"name":10,"type":46},"ie":47}"#,
            r#"{"forallE":{"binderInfo":"implicit","body":47,"name":4,"type":0},"ie":48}"#,
        ],
        48,
    );
    staging_only(with_let).unwrap();
    // {α : Sort u} → (a : (fun x => x) α) → Evil.Foo α
    let with_redex = with_ctor_type(
        &[
            r#"{"ie":46,"lam":{"binderInfo":"default","body":3,"name":10,"type":0}}"#,
            r#"{"app":{"arg":3,"fn":46},"ie":47}"#,
            r#"{"forallE":{"binderInfo":"default","body":6,"name":10,"type":47},"ie":48}"#,
            r#"{"forallE":{"binderInfo":"implicit","body":48,"name":4,"type":0},"ie":49}"#,
        ],
        49,
    );
    staging_only(with_redex).unwrap();
}

/// nanoda reduces a constructor's type before it checks it; Lean's kernel takes it as written. A
/// type that only reduces to a telescope, through a definition or a `let` in head position,
/// hides its fields from a rule that reads the type as written. These four blocks declare
/// `Foo (α : Type) : Type` with `mk : {α : Type} → K Foo α`, where `K F α` unfolds to
/// `F α → F α`, to the self-nested `F (F Prop) → F α`, or to `F (F α) → F α`. Without the
/// written-out rule the first two are accepted as they stand, and on the last two the check does
/// not return.
#[test]
fn constructor_type_behind_a_definition_is_refused() {
    assert_not_written_out("ctor_behind_def_101.ndjson");
}

#[test]
fn constructor_type_behind_a_let_in_head_position_is_refused() {
    assert_not_written_out("ctor_behind_head_let_101.ndjson");
}

#[test]
fn self_nested_constructor_behind_a_definition_is_refused() {
    assert_not_written_out("self_nested_behind_def_101.ndjson");
}

#[test]
fn looping_self_nested_constructor_behind_a_definition_is_refused() {
    assert_not_written_out("self_nested_loop_behind_def_101.ndjson");
}

/// The self-nested shape behind a definition again, hand-written with the flags and the recursor
/// under which the whole check accepted it.
#[test]
fn self_nested_constructor_that_was_accepted_is_refused() {
    assert_not_written_out("self_nested_behind_def_as_accepted_101.ndjson");
}

fn assert_not_written_out(file: &str) {
    match run(file, "Evil.t") {
        Err(Error::Policy(m)) => assert!(
            m.contains("staged form") && m.contains("written out"),
            "{file}: {m}"
        ),
        other => panic!("{file}: expected a staging refusal, got {other:?}"),
    }
}

#[test]
fn constructor_type_with_too_few_binders_is_refused() {
    // {α : Sort u} → Evil.Foo α, for a constructor declared with one field
    let e = with_ctor_type(
        &[r#"{"forallE":{"binderInfo":"implicit","body":9,"name":4,"type":0},"ie":46}"#],
        46,
    );
    assert_refused_with(e, "written out");
}

#[test]
fn constructor_type_that_ends_elsewhere_is_refused() {
    // {α : Sort u} → (a : α) → α
    let e = with_ctor_type(
        &[
            r#"{"forallE":{"binderInfo":"default","body":5,"name":10,"type":3},"ie":46}"#,
            r#"{"forallE":{"binderInfo":"implicit","body":46,"name":4,"type":0},"ie":47}"#,
        ],
        47,
    );
    assert_refused_with(e, "does not end in its inductive type");
}

/// Ordinary private inductive types, as Lean v4.36.0 exports them, pass the whole check: no
/// field and recursive fields, a parameter, indexed families in a mutual block, nesting through
/// another inductive type, and a structure. Every declaration is private here.
#[test]
fn ordinary_private_inductives_pass() {
    run("staged_private_inductives.ndjson", "Staged.t").unwrap();
}

/// The rule accepts every inductive block Lean itself exports, even when all of them are held to
/// it as if private. Reads the `T1-*` and `T2*-*` exports in `PICO_LEAN_EXPORTS` (written by
/// `tests/scripts/gen_exports.sh`) and, if set, every export in the directory
/// `PICO_LEAN_ETHLIB_EXPORTS`.
#[test]
#[ignore = "needs PICO_LEAN_EXPORTS"]
fn every_block_lean_exports_is_in_staged_form() {
    use pico_lean_statement::canon::{has_unsafe_marker, Analysis, Kind};
    let dir = |var: &str| std::env::var_os(var).map(std::path::PathBuf::from);
    let fixtures = dir("PICO_LEAN_EXPORTS")
        .expect("set PICO_LEAN_EXPORTS to the directory tests/scripts/gen_exports.sh wrote");
    let mut files = Vec::new();
    for (d, all) in [
        (Some(fixtures), false),
        (dir("PICO_LEAN_ETHLIB_EXPORTS"), true),
    ] {
        let Some(d) = d else { continue };
        let entries = std::fs::read_dir(&d).unwrap_or_else(|e| panic!("{}: {e}", d.display()));
        for e in entries.flatten() {
            let name = e.file_name().to_string_lossy().into_owned();
            let sample = name.starts_with("T1-") || name.starts_with("T2");
            if name.ends_with(".ndjson") && (all || sample) {
                files.push(e.path());
            }
        }
    }
    assert!(!files.is_empty());
    let (mut blocks, mut checked) = (0, 0);
    for f in files {
        let export = std::fs::read(&f).unwrap();
        // The parser ends the process on an unsafe record.
        if has_unsafe_marker(&export) {
            continue;
        }
        let bin = pico_lean_statement::encode_export(&export).unwrap();
        let (ef, _) = pico_lean_statement::parse_export_binary(&bin)
            .unwrap_or_else(|e| panic!("{}: {e}", f.display()));
        let a = Analysis::new(&ef).unwrap();
        let public = vec![false; a.keys.len()];
        pico_lean_statement::checker::check_block_staging(&ef, &a, &public)
            .unwrap_or_else(|e| panic!("{}: {e}", f.display()));
        blocks += a
            .units
            .iter()
            .filter(|u| a.kinds[u.0] == Kind::Inductive)
            .count();
        checked += 1;
    }
    eprintln!("{blocks} inductive blocks in {checked} exports are in staged form");
}

/// The private inductives of the T1 fixtures (plain, mutual with indices, and nested through
/// `List`: the matrix's P7a and P7b) still pass the whole guest check. The public environment is
/// the export minus the sample's own namespace.
#[test]
#[ignore = "needs PICO_LEAN_EXPORTS"]
fn private_inductives_from_lean_pass_the_guest_check() {
    use pico_lean_statement::pubenv::{build_public_env_with, prune_for_guest};
    let dir = std::env::var_os("PICO_LEAN_EXPORTS")
        .expect("set PICO_LEAN_EXPORTS to the directory tests/scripts/gen_exports.sh wrote");
    for sample in ["T1-posinductives", "T1-privinductive"] {
        let path = std::path::Path::new(&dir).join(format!("{sample}.ndjson"));
        let export = std::fs::read(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        let env = build_public_env_with(&export, None, false).unwrap();
        let library = env
            .tree
            .leaves()
            .iter()
            .filter(|l| !l.name.split('.').any(|c| c == "Foo"))
            .cloned()
            .collect();
        let tree = PublicEnvTree::new(library).unwrap();
        let pruned = prune_for_guest(&export, &tree).unwrap();
        assert!(pruned.witness.private.len() > 2, "{sample}");
        let req = GuestRequest {
            target: "Foo.my_add_comm".into(),
            axiom_whitelist: env.whitelist,
            public_env_root: tree.root(),
            verifier_challenge: [0; 32],
        };
        std::thread::Builder::new()
            .stack_size(256 << 20)
            .spawn(move || check_export(&req, &pruned.export, &pruned.witness).map(|_| ()))
            .unwrap()
            .join()
            .unwrap()
            .unwrap_or_else(|e| panic!("{sample}: {e}"));
    }
}
