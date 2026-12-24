//! Checks of the split that the other tests leave unheld: with any one of them removed from
//! the source, the rest of the suite still passes. Each test names the mistake it is for.
//!
//! - the checker runs on every kind of declaration, and on every member of a block;
//! - the unit digest binds every field of an assumed copy;
//! - every member of a unit is proved public or absent, not only the first;
//! - the axioms a leaf admits are the ones it commits, and an unclean public unit does not load;
//! - a leaf's salt and checker identity reach its record, and the aggregator's row of leaf
//!   programs survives the encoding;
//! - counts and magics are refused for their own reason;
//! - the aggregator's walk, against its rules written out as nested loops.

mod common;
use std::collections::HashSet;

use common::*;
use pico_lean_statement::{
    aggregate, axiom_whitelist_digest, build_leaf_witness,
    canon::{parse_export, Analysis, Kind},
    decode_agg_request, decode_leaf_witness, encode_leaf_witness, name_key_of_str,
    pubenv::{prune_for_leaf, LeafPruned},
    split_context, AggLeaf, AggRequest, AxiomSpec, EnvLeaf, Error, GuestRequest, LeafOptions,
    LeafProgram, LeafWitness, NonMembershipProof, PublicEnvTree, PublicStatement,
};
use serde_json::{json, Value};

fn key(n: &str) -> Vec<u8> {
    name_key_of_str(n)
}

fn chain() -> Case {
    Case::new(&fixture("Chain"), &["Priv"], "Priv.target")
}

fn run(
    case: &Case,
    export: &[u8],
    w: &LeafWitness,
) -> Result<pico_lean_statement::LeafChecked, Refusal> {
    run_leaf(&LeafOptions::default(), &case.request, export, w, 5)
}

/// Shift every expression id at or above `from` by `by`, definitions and references.
fn shift_exprs(v: &mut Value, from: u64, by: u64) {
    let bump = |x: &mut Value| {
        if let Some(n) = x.as_u64() {
            if n >= from {
                *x = json!(n + by);
            }
        }
    };
    let o = v.as_object_mut().unwrap();
    if let Some(x) = o.get_mut("ie") {
        bump(x);
    }
    for (tag, fields) in [
        ("app", &["fn", "arg"][..]),
        ("lam", &["type", "body"]),
        ("forallE", &["type", "body"]),
        ("letE", &["type", "value", "body"]),
        ("proj", &["struct"]),
        ("def", &["type", "value"]),
        ("thm", &["type", "value"]),
        ("opaque", &["type", "value"]),
        ("axiom", &["type"]),
        ("quot", &["type"]),
    ] {
        if let Some(b) = o.get_mut(tag) {
            for f in fields {
                if let Some(x) = b.get_mut(*f) {
                    bump(x);
                }
            }
        }
    }
    if let Some(b) = o.get_mut("inductive") {
        for list in ["types", "ctors", "recs"] {
            for m in b[list].as_array_mut().unwrap() {
                bump(&mut m["type"]);
                if let Some(rules) = m.get_mut("rules") {
                    for r in rules.as_array_mut().unwrap() {
                        bump(&mut r["rhs"]);
                    }
                }
            }
        }
    }
}

/// Insert expression records just before the line that declares `decl`; `make` gets the id of the
/// first one. Returns that id.
fn insert_exprs(r: &mut Records, decl: &str, make: impl Fn(u64) -> Vec<Value>) -> u64 {
    let at = r.line_of(decl);
    let next = r.lines[..at]
        .iter()
        .filter_map(|l| l.get("ie").and_then(|x| x.as_u64()))
        .max()
        .unwrap()
        + 1;
    let new = make(next);
    for l in &mut r.lines[at..] {
        shift_exprs(l, next, new.len() as u64);
    }
    for (k, l) in new.into_iter().enumerate() {
        r.lines.insert(at + k, l);
    }
    next
}

/// The expression record with id `id`.
fn expr(r: &Records, id: u64) -> Value {
    r.lines
        .iter()
        .find(|l| l.get("ie").and_then(|x| x.as_u64()) == Some(id))
        .unwrap()
        .clone()
}

// ------------------------------------------------------------------------------------------------
// 1. Every kind of declaration is checked, not only theorems and one definition.

#[test]
fn a_wrong_declaration_of_every_kind_is_refused() {
    let case = chain();
    let whole = prune_for_leaf(&case.pruned.export, &case.tree, 0..case.units.len()).unwrap();
    type Edit = Box<dyn Fn(&mut Records)>;
    let edits: Vec<(&str, Edit)> = vec![
        (
            "an opaque constant's value of another type",
            Box::new(|r| {
                let v = r.decl("Lib.N.add")["value"].clone();
                r.decl("Priv.secret")["value"] = v;
            }),
        ),
        (
            "a definition's value of another type",
            Box::new(|r| {
                let v = r.decl("Lib.N.add")["value"].clone();
                r.decl("Priv.double")["value"] = v;
            }),
        ),
        (
            "a recursor's K flag",
            Box::new(|r| r.decl("Priv.Ev.rec")["k"] = json!(true)),
        ),
        (
            "a recursor rule's right-hand side",
            Box::new(|r| {
                let v = r.decl("Priv.Ev.rec")["rules"][1]["rhs"].clone();
                r.decl("Priv.Ev.rec")["rules"][0]["rhs"] = v;
            }),
        ),
        (
            "a recursor's type",
            Box::new(|r| {
                let v = r.decl("Priv.Od.rec")["type"].clone();
                r.decl("Priv.Ev.rec")["type"] = v;
            }),
        ),
        (
            "a block's recursive flag",
            Box::new(|r| r.decl("Priv.Box")["isRec"] = json!(true)),
        ),
        (
            "an inductive type's index count",
            Box::new(|r| r.decl("Priv.Box")["numIndices"] = json!(1)),
        ),
    ];
    for seal in [false, true] {
        let options = LeafOptions {
            seal_checked_theorems: seal,
            ..Default::default()
        };
        run_leaf(&options, &case.request, &whole.export, &whole.witness, 0).unwrap();
        for (what, edit) in &edits {
            let mut r = Records::parse(&whole.export);
            edit(&mut r);
            let got = run_leaf(&options, &case.request, &r.bytes(), &whole.witness, 0);
            assert!(
                matches!(got, Err(Refusal::Panic(_))),
                "{what}, sealing {seal}: accepted or refused elsewhere: {got:?}"
            );
        }
    }
}

/// A block Lean refuses and only nanoda's check of the inductive type itself refuses: `Bad.mk :
/// (Bad -> N) -> Bad`, not strictly positive. It passes the staging rule.
#[test]
fn a_non_positive_block_is_refused_by_the_checker() {
    let case = chain();
    let u = case.unit_of("Priv.Rose");
    let leaf = prune_for_leaf(&case.pruned.export, &case.tree, 0..u + 1).unwrap();
    let mut r = Records::parse(&leaf.export);
    // `Priv.Rose.node : Box Rose -> Rose` becomes `(Rose -> N) -> Rose`.
    let ctor_ty = r.decl("Priv.Rose.node")["type"].as_u64().unwrap();
    let pi = expr(&r, ctor_ty);
    let rose = pi["forallE"]["body"].as_u64().unwrap();
    let n_ty = expr(&r, r.clone().decl("Lib.N.succ")["type"].as_u64().unwrap())["forallE"]["type"]
        .as_u64()
        .unwrap();
    let name = pi["forallE"]["name"].clone();
    let id = insert_exprs(&mut r, "Priv.Rose", |i| {
        vec![
            json!({"forallE": {"binderInfo": "default", "body": n_ty, "name": name, "type": rose}, "ie": i}),
            json!({"forallE": {"binderInfo": "default", "body": rose, "name": name, "type": i}, "ie": i + 1}),
        ]
    });
    r.decl("Priv.Rose.node")["type"] = json!(id + 1);
    // Without its recursors, which would no longer fit and be refused in their own checks.
    let at = r.line_of("Priv.Rose");
    r.lines[at]["inductive"]["recs"] = json!([]);
    let export = r.bytes();
    let witness = build_leaf_witness(&case.tree, &export, &HashSet::new()).unwrap();
    match run(&case, &export, &witness) {
        Err(Refusal::Panic(m)) => {
            eprintln!("refused by nanoda: {m}");
            assert!(!m.contains("recursor"), "{m}")
        }
        other => panic!("{other:?}"),
    }
}

// ------------------------------------------------------------------------------------------------
// 2. A name nobody declared, hidden in a discarded argument, in every position of a declaration.

#[test]
fn a_hidden_undeclared_name_is_refused_in_every_position() {
    let case = chain();
    let base = {
        let l = prune_for_leaf(&case.pruned.export, &case.tree, 0..case.units.len()).unwrap();
        // `Priv.target` is declared by nobody from here on.
        let mut r = Records::parse(&l.export);
        r.remove("Priv.target");
        // Every name first, so that any place can mention any name.
        let (names, rest): (Vec<Value>, Vec<Value>) = r.lines[1..]
            .iter()
            .cloned()
            .partition(|l| l.get("in").is_some());
        r.lines.truncate(1);
        r.lines.extend(names);
        r.lines.extend(rest);
        r
    };
    let witness_of =
        |export: &[u8]| build_leaf_witness(&case.tree, export, &HashSet::new()).unwrap();
    let request = GuestRequest {
        target: "Priv.add_zero".into(),
        ..case.request.clone()
    };
    let run = |r: &Records| {
        let export = r.bytes();
        run_leaf(
            &LeafOptions::default(),
            &request,
            &export,
            &witness_of(&export),
            0,
        )
    };
    run(&base).unwrap();
    let missing = base.name_id("Priv.target");
    let known = base.name_id("Lib.N.zero");
    // Every position is tried with a declared name first, as a control, and then with the
    // undeclared one.
    let positions: Vec<(&str, &str)> = vec![
        ("a definition's type", "Priv.double:type"),
        ("a definition's value", "Priv.double:value"),
        ("a theorem's type", "Priv.ev_two:type"),
        ("a theorem's proof", "Priv.ev_two:value"),
        ("an opaque constant's value", "Priv.secret:value"),
        ("an inductive type's type", "Priv.Pair:type"),
        ("a recursor's type", "Priv.Pair.rec:type"),
        ("a recursor rule's right-hand side", "Priv.Pair.rec:rhs"),
        ("a constructor's field type", "Priv.Pair.mk:field"),
        ("a constructor's parameter type", "Priv.Box.mk:field"),
    ];
    let mut report = Vec::new();
    for (what, place) in positions {
        let (decl, field) = place.split_once(':').unwrap();
        for as_let in [false, true] {
            let mut verdicts = Vec::new();
            for c in [known, missing] {
                let mut r = base.clone();
                let new = match field {
                    "rhs" => {
                        let x = r.decl(decl)["rules"][0]["rhs"].as_u64().unwrap();
                        hide_once(&mut r, decl, x, c, as_let)
                    }
                    "field" => {
                        // The type of the constructor's first binder.
                        let t = r.decl(decl)["type"].as_u64().unwrap();
                        let pi = expr(&r, t)["forallE"].clone();
                        let f = hide_once(&mut r, decl, pi["type"].as_u64().unwrap(), c, as_let);
                        insert_exprs(&mut r, decl, |i| {
                            let mut pi = pi.clone();
                            pi["type"] = json!(f);
                            vec![json!({"forallE": pi, "ie": i})]
                        })
                    }
                    f => {
                        let x = r.decl(decl)[f].as_u64().unwrap();
                        hide_once(&mut r, decl, x, c, as_let)
                    }
                };
                match field {
                    "rhs" => r.decl(decl)["rules"][0]["rhs"] = json!(new),
                    "field" => r.decl(decl)["type"] = json!(new),
                    f => r.decl(decl)[f] = json!(new),
                }
                verdicts.push(match run(&r) {
                    Ok(_) => "accepted".to_string(),
                    Err(e) => e.message().chars().take(160).collect(),
                });
            }
            let form = if as_let { "let" } else { "redex" };
            report.push(format!(
                "{what}, {form}: declared name: {}; undeclared: {}",
                verdicts[0], verdicts[1]
            ));
            assert_eq!(verdicts[0], "accepted", "{what}, {form}: the control");
            assert!(
                verdicts[1].contains("not found in the environment"),
                "{what}, {form}: {}",
                verdicts[1]
            );
        }
    }
    for l in &report {
        eprintln!("{l}");
    }
}

/// `hide`, with the constants the table already has left out.
fn hide_once(r: &mut Records, decl: &str, x: u64, c: u64, as_let: bool) -> u64 {
    let find = |r: &Records, want: &Value| {
        let at = r.line_of(decl);
        r.lines[..at]
            .iter()
            .find(|l| l.get("const") == Some(want))
            .map(|l| l["ie"].as_u64().unwrap())
    };
    let n_ty = json!({"name": r.name_id("Lib.N"), "us": []});
    let cst = json!({"name": c, "us": []});
    let get = |r: &mut Records, want: &Value| match find(r, want) {
        Some(i) => i,
        None => {
            // A constant declared after this place: remove its later record by making this one the
            // only one is not possible without renumbering, so take a fresh level-free wrapper.
            let later = r.lines.iter().position(|l| l.get("const") == Some(want));
            let id = insert_exprs(r, decl, |i| vec![json!({"const": want, "ie": i})]);
            if later.is_some() {
                // Drop the later duplicate: point its uses at the new record and renumber down.
                let at = r
                    .lines
                    .iter()
                    .rposition(|l| l.get("const") == Some(want))
                    .unwrap();
                let old = r.lines[at]["ie"].as_u64().unwrap();
                r.lines.remove(at);
                for l in &mut r.lines[at..] {
                    redirect(l, old, id);
                }
            }
            id
        }
    };
    let c = get(r, &cst);
    let n = get(r, &n_ty);
    let id = insert_exprs(r, decl, |i| {
        if as_let {
            vec![
                json!({"letE": {"body": x, "name": 1, "nondep": false, "type": n, "value": c}, "ie": i}),
            ]
        } else {
            vec![
                json!({"lam": {"binderInfo": "default", "body": x, "name": 1, "type": n}, "ie": i}),
                json!({"app": {"arg": c, "fn": i}, "ie": i + 1}),
            ]
        }
    });
    if as_let {
        id
    } else {
        id + 1
    }
}

/// References to `old` go to `new`; ids above `old` move down by one.
fn redirect(v: &mut Value, old: u64, new: u64) {
    fn walk(v: &mut Value, f: &dyn Fn(u64) -> u64, tag: &str) {
        let is_expr = |k: &str| {
            matches!(
                (tag, k),
                (_, "ie")
                    | ("app", "fn" | "arg")
                    | ("lam" | "forallE", "type" | "body")
                    | ("letE", "type" | "value" | "body")
                    | ("proj", "struct")
                    | ("def" | "thm" | "opaque", "type" | "value")
                    | ("axiom" | "quot" | "types" | "ctors" | "recs", "type")
                    | ("rules", "rhs")
            )
        };
        match v {
            Value::Object(o) => {
                for (k, x) in o.iter_mut() {
                    if is_expr(k) && x.is_u64() {
                        *x = json!(f(x.as_u64().unwrap()));
                    } else {
                        walk(x, f, k);
                    }
                }
            }
            Value::Array(a) => a.iter_mut().for_each(|x| walk(x, f, tag)),
            _ => {}
        }
    }
    walk(
        v,
        &|n| {
            if n == old {
                new
            } else if n > old {
                n - 1
            } else {
                n
            }
        },
        "",
    );
}

/// The attack fixture works: with the forged body unfolded, nanoda accepts the false theorem, and
/// with `reach_zero` an axiom it does not. Without this a fixture that lost its forged body would
/// leave `an_assumed_theorem_never_lends_its_proof_body` passing for another reason.
#[test]
fn the_forged_body_proves_the_false_theorem_when_it_is_unfolded() {
    use nanoda_lib::env::Declar;
    let accepts = |axiom: bool| {
        checked(move || {
            let mut ef = parse_export(&fixture("Forged"))?;
            let a = Analysis::new(&ef)?;
            let at = |n: &str| a.find_key(&key(n)).unwrap();
            if axiom {
                let (_, d) = ef.declars.get_index_mut(at("Priv.reach_zero")).unwrap();
                let info = *d.info();
                *d = Declar::Axiom { info };
            }
            for n in ["Priv.bad", "Priv.target"] {
                ef.check_declar(ef.declars.get_index(at(n)).unwrap().1);
            }
            Ok(())
        })
    };
    accepts(false).unwrap();
    assert!(matches!(accepts(true), Err(Refusal::Panic(_))));
}

// ------------------------------------------------------------------------------------------------
// 3. What an assumed declaration is held to: every field of every record.

/// A leaf that assumes every private declaration but one, and establishes that one, which needs
/// none of them. Whatever is altered in an assumed record, the leaf cannot see; the entry it
/// commits must differ from the established one, and the aggregator must say so.
#[test]
fn every_field_of_an_assumed_copy_is_bound() {
    let case = chain();
    let whole = case.split(&[]).unwrap().leaves.remove(0);
    let lone = "Priv.add_zero";
    let mut r = Records::parse(
        &prune_for_leaf(&case.pruned.export, &case.tree, 0..case.units.len())
            .unwrap()
            .export,
    );
    // The lone theorem last, so that no alteration comes after it.
    let at = r.line_of(lone);
    let line = r.lines.remove(at);
    r.lines.push(line);
    let all: Vec<String> = case
        .units
        .iter()
        .flatten()
        .filter(|n| *n != lone)
        .cloned()
        .collect();
    let assumed: HashSet<Vec<u8>> = all.iter().map(|n| key(n)).collect();
    let request = GuestRequest {
        target: lone.into(),
        ..case.request.clone()
    };
    let before = AggLeaf {
        assumed: vec![],
        established: whole
            .established
            .iter()
            .filter(|e| e.key != key(lone))
            .cloned()
            .collect(),
        target: None,
        salt: [0; 32],
    };
    let verdict = |r: &Records| -> Result<(), String> {
        let export = r.bytes();
        let witness = match checked_witness(&case, &export, &assumed) {
            Ok(w) => w,
            Err(e) => return Err(format!("host: {e}")),
        };
        let leaf = run_leaf(&LeafOptions::default(), &request, &export, &witness, 0)
            .map_err(|e| format!("leaf: {}", e.message()))?;
        let mut agg = AggRequest::from_leaves(0, &request, &[leaf]);
        agg.leaves.insert(0, before.clone());
        aggregate(&programs(), &agg).map_err(|e| format!("aggregator: {e}"))?;
        Ok(())
    };
    verdict(&r).unwrap();

    // What the digest is meant to leave out: a theorem's proof, `all` of a single declaration, the
    // reflexive flag, and the exact number of nested types.
    let unbound = |tag: &str, field: &str| {
        matches!(
            (tag, field),
            ("thm", "value") | ("def" | "thm" | "opaque", "all") | ("types", "isReflexive")
        )
    };
    let other_expr = |r: &Records, id: u64| -> Vec<u64> {
        // Two closed expressions declared early: the type of `N.add` and `N` itself.
        let mut r = r.clone();
        let a = r.decl("Lib.N.add")["type"].as_u64().unwrap();
        let b = r.decl("Lib.one")["type"].as_u64().unwrap();
        [a, b].into_iter().filter(|&x| x != id).collect()
    };
    let (mut by_aggregator, mut elsewhere, mut skipped) = (0, Vec::new(), 0);
    let mut try_one =
        |what: String, r2: Records, must_differ: bool| match (verdict(&r2), must_differ) {
            (Err(e), true) if e.contains("another digest") => by_aggregator += 1,
            (Err(e), true) => elsewhere.push(format!("{what}: {e}")),
            (Ok(()), true) => panic!("{what}: an altered copy was accepted"),
            (Ok(()), false) => skipped += 1,
            (Err(e), false) => panic!("{what}: {e}"),
        };
    for name in &all {
        let (tag, body) = {
            let mut r2 = r.clone();
            let line = r2.lines[r2.line_of(name)].clone();
            let tag = ["def", "thm", "opaque"]
                .iter()
                .find(|t| line.get(**t).is_some());
            let tag = tag.map(|t| t.to_string()).unwrap_or_else(|| {
                let id = r.name_id(name);
                let l = ["types", "ctors", "recs"].iter().find(|l| {
                    line["inductive"][**l]
                        .as_array()
                        .unwrap()
                        .iter()
                        .any(|m| m["name"] == id)
                });
                l.unwrap().to_string()
            });
            (tag, r2.decl(name).clone())
        };
        for (field, v) in body.as_object().unwrap() {
            if ["name", "safety", "isUnsafe"].contains(&field.as_str()) {
                continue;
            }
            let must = !unbound(&tag, field);
            let alternatives: Vec<Value> = match (field.as_str(), v) {
                ("type" | "value", Value::Number(n)) => other_expr(&r, n.as_u64().unwrap())
                    .into_iter()
                    .map(|x| json!(x))
                    .collect(),
                ("levelParams", Value::Array(a)) => {
                    // Name 3 is the library's universe `u`; a parameter added or removed.
                    if a.iter().any(|x| x == 3) {
                        vec![json!([])]
                    } else {
                        vec![json!([3])]
                    }
                }
                ("hints", _) => vec![json!("opaque"), json!("abbrev"), json!({"regular": 77})]
                    .into_iter()
                    .filter(|x| x != v)
                    .collect(),
                ("rules", Value::Array(a)) => {
                    let mut out = Vec::new();
                    if !a.is_empty() {
                        out.push(json!(a[1..]));
                        for f in ["nfields", "rhs", "ctor"] {
                            let mut b = a.clone();
                            b[0][f] = match f {
                                "nfields" => json!(b[0][f].as_u64().unwrap() + 1),
                                "rhs" => json!(other_expr(&r, b[0][f].as_u64().unwrap())[0]),
                                _ => json!(r.name_id("Lib.N.zero")),
                            };
                            out.push(json!(b));
                        }
                    }
                    if a.len() > 1 {
                        out.push(json!(a.iter().rev().collect::<Vec<_>>()));
                    }
                    out
                }
                (_, Value::Array(a)) if a.len() > 1 => {
                    vec![json!(a.iter().rev().collect::<Vec<_>>())]
                }
                (_, Value::Array(_)) => vec![],
                ("numNested", Value::Number(n)) => {
                    vec![json!(if n.as_u64() == Some(0) { 1 } else { 0 })]
                }
                (_, Value::Number(n)) => vec![json!(n.as_u64().unwrap() + 1)],
                (_, Value::Bool(b)) => vec![json!(!b)],
                other => panic!("{name}.{field}: {other:?}"),
            };
            for alt in alternatives {
                let mut r2 = r.clone();
                r2.decl(name)[field.as_str()] = alt.clone();
                try_one(format!("{name} ({tag}).{field} = {alt}"), r2, must);
            }
        }
        // Another kind.
        let as_def = json!({"name": body["name"], "levelParams": body["levelParams"], "type": body["type"],
            "value": body["value"], "hints": "opaque", "safety": "safe", "all": [body["name"]]});
        let as_thm = json!({"name": body["name"], "levelParams": body["levelParams"], "type": body["type"],
            "value": body["value"], "all": [body["name"]]});
        let as_opaque = json!({"name": body["name"], "levelParams": body["levelParams"], "type": body["type"],
            "value": body["value"], "isUnsafe": false, "all": [body["name"]]});
        for (t, b) in [("def", as_def), ("thm", as_thm), ("opaque", as_opaque)] {
            if ["def", "thm", "opaque"].contains(&tag.as_str()) && t != tag {
                let mut r2 = r.clone();
                r2.retag(name, t, b);
                try_one(format!("{name}: {tag} as {t}"), r2, true);
            }
        }
        // A recursor left out of its block.
        if tag == "recs" {
            let mut r2 = r.clone();
            let id = r2.name_id(name);
            let at = r2.line_of(name);
            r2.lines[at]["inductive"]["recs"]
                .as_array_mut()
                .unwrap()
                .retain(|m| m["name"] != id);
            try_one(format!("{name} left out of its block"), r2, true);
        }
    }
    eprintln!("{by_aggregator} altered copies refused by the aggregator for their digest; {skipped} alterations of unbound fields accepted; {} refused elsewhere:", elsewhere.len());
    for e in &elsewhere {
        eprintln!("  {}", e.chars().take(200).collect::<String>());
    }
    assert!(by_aggregator > 100, "{by_aggregator}");
}

fn checked_witness(
    case: &Case,
    export: &[u8],
    assumed: &HashSet<Vec<u8>>,
) -> Result<LeafWitness, String> {
    let (export, assumed) = (export.to_vec(), assumed.clone());
    let leaves = case.tree.leaves().to_vec();
    checked(move || build_leaf_witness(&PublicEnvTree::new(leaves).unwrap(), &export, &assumed))
        .map_err(|e| e.message())
}

// ------------------------------------------------------------------------------------------------
// 4. The class of a unit is proved for each of its members, against the leaf's own root.

/// The honest witness of `leaf` with every path taken from `tree`.
fn witness_in(tree: &PublicEnvTree, w: &LeafWitness) -> LeafWitness {
    LeafWitness {
        leaf_count: tree.len(),
        public: w
            .public
            .iter()
            .map(|(k, _)| (k.clone(), tree.membership(k).unwrap()))
            .collect(),
        assumed: w.assumed.clone(),
        established: w
            .established
            .iter()
            .map(|(k, p)| {
                (
                    k.clone(),
                    tree.non_membership(k)
                        .unwrap_or(NonMembershipProof { ..p.clone() }),
                )
            })
            .collect(),
    }
}

fn witness_error(r: Result<pico_lean_statement::LeafChecked, Refusal>, why: &str) {
    match r {
        Err(Refusal::Error(Error::Witness(m))) => assert!(m.contains(why), "{m}, expected {why}"),
        other => panic!("expected a witness error ({why}), got {other:?}"),
    }
}

#[test]
fn every_member_of_a_unit_is_proved_public_or_absent() {
    let case = chain();
    let leaf = prune_for_leaf(&case.pruned.export, &case.tree, 0..case.units.len()).unwrap();
    // Each member of each established block in turn is a name of the public tree.
    for unit in case.units.iter().filter(|u| u.len() > 1) {
        for member in unit {
            let mut leaves = case.tree.leaves().to_vec();
            leaves.push(EnvLeaf {
                name: member.clone(),
                key: key(member),
                digest: [7; 32],
                axioms_ok: true,
            });
            let tree = PublicEnvTree::new(leaves).unwrap();
            let request = GuestRequest {
                public_env_root: tree.root(),
                ..case.request.clone()
            };
            let r = run_leaf(
                &LeafOptions::default(),
                &request,
                &leaf.export,
                &witness_in(&tree, &leaf.witness),
                0,
            );
            witness_error(r, "is in the public environment");
        }
    }
    // Each member of a public block in turn has a path that does not verify.
    for member in ["Lib.N", "Lib.N.zero", "Lib.N.succ", "Lib.N.rec"] {
        let mut w = leaf.witness.clone();
        let p = w
            .public
            .iter_mut()
            .find(|(k, _)| *k == key(member))
            .unwrap();
        p.1.siblings[0][0] ^= 1;
        witness_error(run(&case, &leaf.export, &w), "not a loadable public unit");
    }
    // An entry of the public list for a name the export does not hold.
    let mut w = leaf.witness.clone();
    let path = w.public[0].1.clone();
    w.public.push((key("Lib.nowhere"), path));
    witness_error(run(&case, &leaf.export, &w), "unused witness entries");
}

/// A public unit whose axiom closure is not clean is in the tree, and no leaf may load it.
#[test]
fn an_unclean_public_unit_does_not_load() {
    let case = chain();
    let leaf = prune_for_leaf(&case.pruned.export, &case.tree, 0..case.units.len()).unwrap();
    for name in ["Lib.Same.trans", "Lib.N.succ", "Lib.one"] {
        let mut leaves = case.tree.leaves().to_vec();
        leaves
            .iter_mut()
            .find(|l| l.name == name)
            .unwrap()
            .axioms_ok = false;
        let tree = PublicEnvTree::new(leaves).unwrap();
        let request = GuestRequest {
            public_env_root: tree.root(),
            ..case.request.clone()
        };
        let r = run_leaf(
            &LeafOptions::default(),
            &request,
            &leaf.export,
            &witness_in(&tree, &leaf.witness),
            0,
        );
        witness_error(r, "not a loadable public unit");
    }
}

// ------------------------------------------------------------------------------------------------
// 5. The axiom rules and the whitelist in the context, on a committed fixture.

/// `Chain` with the library theorem `Same.trans` an axiom named `name`.
fn with_public_axiom(name: Option<&str>) -> (Vec<u8>, AxiomSpec) {
    let mut r = Records::parse(&fixture("Chain"));
    let d = r.decl("Lib.Same.trans").clone();
    r.retag(
        "Lib.Same.trans",
        "axiom",
        json!({"name": d["name"], "levelParams": d["levelParams"],
        "type": d["type"], "isUnsafe": false}),
    );
    if let Some(n) = name {
        r.rename_to_root("Lib.Same.trans", n);
    }
    let export = r.bytes();
    let a = Analysis::new(&parse_export(&export).unwrap()).unwrap();
    let i = (0..a.keys.len())
        .find(|&i| a.kinds[i] == Kind::Axiom)
        .unwrap();
    (
        export,
        AxiomSpec {
            name: a.names[i].clone(),
            digest: a.decl_digests[i],
        },
    )
}

fn axiom_case(export: &[u8], w: Vec<AxiomSpec>) -> Case {
    let a = Analysis::new(&parse_export(export).unwrap()).unwrap();
    let leaves = (0..a.keys.len())
        .filter(|&i| !a.names[i].starts_with("Priv."))
        .map(|i| EnvLeaf {
            name: a.names[i].clone(),
            key: a.keys[i].clone(),
            digest: a.unit_digest(i),
            axioms_ok: true,
        })
        .collect();
    Case::with_tree(
        export,
        PublicEnvTree::new(leaves).unwrap(),
        w,
        "Priv.target",
    )
}

#[test]
fn the_axioms_a_leaf_admits_are_the_ones_it_commits() {
    let (export, spec) = with_public_axiom(None);
    let case = axiom_case(&export, vec![spec.clone()]);
    let want = PublicStatement::expected(
        &export,
        "Priv.target",
        case.tree.root(),
        std::slice::from_ref(&spec),
    )
    .unwrap();
    assert_eq!(
        want.axiom_whitelist_digest,
        axiom_whitelist_digest(std::slice::from_ref(&spec))
    );
    assert_ne!(want.axiom_whitelist_digest, axiom_whitelist_digest(&[]));
    assert_eq!(case.unsplit().unwrap(), want);
    let split = case.split(&[12]).unwrap();
    assert!(oracle_accepts(&split.aggregated.claims, &split.leaves));
    assert_eq!(
        split.aggregated.statement,
        want.clone().with_split_checker()
    );
    for l in &split.leaves {
        let id = LeafOptions::default().checker_id;
        assert_eq!(
            l.record.context,
            split_context(&id, &case.tree.root(), &want.axiom_whitelist_digest)
        );
    }

    // The same leaf inputs under a request that does not admit the axiom.
    let leaves = case.leaves(&[12]);
    let policy = |request: &GuestRequest, l: &LeafPruned, why: &str| match run_leaf(
        &LeafOptions::default(),
        request,
        &l.export,
        &l.witness,
        0,
    ) {
        Err(Refusal::Error(Error::Policy(m))) => assert!(m.contains(why), "{m}"),
        other => panic!("{why}: {other:?}"),
    };
    for whitelist in [
        vec![],
        vec![AxiomSpec {
            digest: [3; 32],
            ..spec.clone()
        }],
    ] {
        let request = GuestRequest {
            axiom_whitelist: whitelist,
            ..case.request.clone()
        };
        // Every leaf that loads the axiom.
        let holds = |l: &&LeafPruned| {
            l.witness
                .public
                .iter()
                .any(|(k, _)| *k == key("Lib.Same.trans"))
        };
        assert!(leaves.iter().any(|l| holds(&l)));
        for l in leaves.iter().filter(holds) {
            policy(&request, l, "axiom outside the whitelist");
        }
    }
    // sorryAx admitted under another name.
    let (export, spec) = with_public_axiom(Some("sorryAx"));
    assert_eq!(spec.name, "sorryAx");
    let case = axiom_case(
        &export,
        vec![AxiomSpec {
            name: "harmless".into(),
            ..spec
        }],
    );
    let l = prune_for_leaf(&case.pruned.export, &case.tree, 0..case.units.len()).unwrap();
    policy(&case.request, &l, "axiom outside the whitelist");
}

// ------------------------------------------------------------------------------------------------
// 6. The parameters of a leaf reach its record.

#[test]
fn a_leafs_salt_and_checker_id_reach_its_record() {
    let case = chain();
    let l = &case.leaves(&[])[0];
    let mut runs = Vec::new();
    for (id, salt) in [([0xaa; 32], 1), ([0xbb; 32], 1), ([0xbb; 32], 2)] {
        let options = LeafOptions {
            checker_id: id,
            ..Default::default()
        };
        let got = run_leaf(&options, &case.request, &l.export, &l.witness, salt).unwrap();
        assert_eq!(got.record.salt, [salt; 32]);
        assert_eq!(
            got.record.context,
            split_context(&id, &case.tree.root(), &axiom_whitelist_digest(&[]))
        );
        runs.push(got);
    }
    // A table of two rows: each row accepts the leaf run under its checker and no other.
    let table = [
        LeafProgram {
            leaf_id: [1; 8],
            checker_id: [0xaa; 32],
        },
        LeafProgram {
            leaf_id: [2; 8],
            checker_id: [0xbb; 32],
        },
    ];
    for row in 0..2u8 {
        for (i, r) in runs.iter().enumerate() {
            let a = aggregate(
                &table,
                &AggRequest::from_leaves(row, &case.request, std::slice::from_ref(r)),
            )
            .unwrap();
            assert_eq!(
                a.claims[0].record_digest == r.record.digest(),
                (row == 0) == (i == 0),
                "row {row}, run {i}"
            );
            assert_eq!(a.statement.checker_id, table[row as usize].checker_id);
        }
    }
}

// ------------------------------------------------------------------------------------------------
// 7. Decoders: the reason of each refusal.

#[test]
fn counts_and_magics_are_refused_for_their_own_reason() {
    let why = |e: Error, s: &str| assert!(e.to_string().contains(s), "{e}, expected {s}");
    let w = encode_leaf_witness(&LeafWitness::default());
    for m in 0..4 {
        let mut b = w.clone();
        b[m] ^= 1;
        why(decode_leaf_witness(&b).unwrap_err(), "bad magic");
    }
    let unsplit = pico_lean_statement::encode_witness(&Default::default());
    why(decode_leaf_witness(&unsplit).unwrap_err(), "bad magic");
    // Magic, leaf count, then the three counts.
    for at in [12, 16, 20] {
        for n in [1u32 << 8, u32::MAX] {
            let mut b = w.clone();
            b[at..at + 4].copy_from_slice(&n.to_le_bytes());
            why(decode_leaf_witness(&b).unwrap_err(), "count past end");
        }
    }
    let r = AggRequest {
        checker: 0,
        target: "t".into(),
        public_env_root: [0; 32],
        axiom_whitelist_digest: [0; 32],
        leaves: vec![AggLeaf {
            assumed: vec![],
            established: vec![],
            target: None,
            salt: [0; 32],
        }],
    }
    .encode();
    let first = 4 + 1 + 4 + 1 + 64;
    for at in [first, first + 4, first + 8] {
        for n in [1u32 << 10, u32::MAX] {
            let mut b = r.clone();
            b[at..at + 4].copy_from_slice(&n.to_le_bytes());
            why(decode_agg_request(&b).unwrap_err(), "count past end");
        }
    }
}

/// The row of the table is what the request's byte says, in both directions of the codec.
#[test]
fn the_checker_row_survives_the_encoding() {
    let mut r = AggRequest {
        checker: 0,
        target: "t".into(),
        public_env_root: [0; 32],
        axiom_whitelist_digest: [0; 32],
        leaves: vec![],
    };
    for row in [0, 1, 7, 255] {
        r.checker = row;
        assert_eq!(r.encode()[4], row);
        assert_eq!(decode_agg_request(&r.encode()).unwrap().checker, row);
    }
}

/// Another format version that nanoda's parser would read (3.1.x) is refused.
#[test]
fn another_export_format_is_refused_by_a_leaf() {
    let case = chain();
    let l = &case.leaves(&[])[0];
    let mut r = Records::parse(&l.export);
    r.lines[0]["meta"]["format"]["version"] = json!("3.1.9");
    match run(&case, &r.bytes(), &l.witness) {
        Err(Refusal::Error(Error::Policy(m))) => {
            assert!(m.contains("unsupported export format"), "{m}")
        }
        other => panic!("{other:?}"),
    }
}

// ------------------------------------------------------------------------------------------------
// 8. The walk against a plain reading of its rules, on random small lists.

/// Five names, two digests, up to four leaves: small enough that every kind of accident happens.
/// The reference is the rules of the walk as nested loops, with no map.
#[test]
fn the_walk_is_the_rules_read_plainly() {
    use pico_lean_statement::{ListEntry, TargetReport};
    let names = ["P.a", "P.b", "P.c", "P.d", "P.t"];
    let mut state = 0x1319_8a2e_0370_7344u64;
    let mut rand = |n: u64| {
        state = state
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        (state >> 33) % n
    };
    let allowed = |leaves: &[AggLeaf]| -> Option<[u8; 32]> {
        let mut digest = None;
        for (j, l) in leaves.iter().enumerate() {
            let earlier = || leaves[..j].iter().flat_map(|l| &l.established);
            for (i, e) in l.assumed.iter().enumerate() {
                if !earlier().any(|x| x == e) || l.assumed[..i].iter().any(|x| x.key == e.key) {
                    return None;
                }
            }
            if l.established.is_empty() {
                return None;
            }
            for (i, e) in l.established.iter().enumerate() {
                if earlier().chain(&l.established[..i]).any(|x| x.key == e.key) {
                    return None;
                }
            }
            if let Some(t) = l.target {
                if l.established
                    .get(t.index as usize)
                    .is_some_and(|e| e.key == key("P.t"))
                {
                    digest = Some(t.statement_digest);
                }
            }
        }
        digest
    };
    let (mut accepted, mut refused, mut with_assumptions) = (0, 0, 0);
    for round in 0..200_000 {
        // Mostly what an honest split looks like, each entry replaced by an arbitrary one at times.
        let mut leaves: Vec<AggLeaf> = Vec::new();
        for j in 0..1 + rand(4) {
            let known: Vec<ListEntry> = leaves.iter().flat_map(|l| l.established.clone()).collect();
            let any = |rand: &mut dyn FnMut(u64) -> u64| ListEntry {
                key: key(names[rand(names.len() as u64) as usize]),
                digest: [(rand(4) == 0) as u8; 32],
            };
            let mut assumed: Vec<ListEntry> = Vec::new();
            for _ in 0..rand(3) {
                let e = match known.len() as u64 {
                    n if n > 0 && rand(8) > 0 => known[rand(n) as usize].clone(),
                    _ => any(&mut rand),
                };
                assumed.push(e);
            }
            let mut established: Vec<ListEntry> = Vec::new();
            for _ in 0..rand(8).min(1) + rand(2) {
                let e = any(&mut rand);
                if rand(8) == 0 || !known.iter().chain(&established).any(|x| x.key == e.key) {
                    established.push(e);
                }
            }
            // A report: of the target if it is here, or of any index.
            let at = established.iter().position(|e| e.key == key("P.t"));
            let index = if rand(8) == 0 {
                Some(rand(3) as usize)
            } else {
                at
            };
            let target = index.map(|i| TargetReport {
                index: i as u32,
                statement_digest: [j as u8 + 1; 32],
            });
            leaves.push(AggLeaf {
                assumed,
                established,
                target,
                salt: [j as u8; 32],
            });
        }
        let want = allowed(&leaves);
        let request = AggRequest {
            checker: 0,
            target: "P.t".into(),
            public_env_root: [0; 32],
            axiom_whitelist_digest: [0; 32],
            leaves,
        };
        let got = aggregate(&programs(), &request)
            .ok()
            .map(|a| a.statement.statement_digest);
        assert_eq!(got, want, "round {round}: {:?}", request.leaves);
        match got {
            Some(_) => {
                accepted += 1;
                with_assumptions += request.leaves.iter().any(|l| !l.assumed.is_empty()) as usize;
            }
            None => refused += 1,
        }
    }
    eprintln!(
        "{accepted} accepted, {with_assumptions} of them with assumptions; {refused} refused"
    );
    assert!(accepted > 5_000 && with_assumptions > 2_000 && refused > 5_000);
}
