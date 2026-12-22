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
