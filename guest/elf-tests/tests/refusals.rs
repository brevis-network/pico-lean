//! Inputs the native checks refuse, through the ELFs: each run ends with a non-zero exit code,
//! so no proof of it exists and nothing it wrote can be claimed.

mod common;

use common::*;
use pico_lean_elf_tests::{
    emulate, fold_claims,
    host::{agg_main, leaf_main, salt_of, Case},
    sha256, Guest,
};
use pico_lean_statement::{
    leaf_input_elements, name_key_of_str, AggRequest, Claim, GuestRequest, LeafChecked,
    LeafWitness, NonMembershipProof,
};

/// The native check and the leaf ELF both refuse `inputs`.
fn leaf_refuses(what: &str, inputs: &[Vec<u8>]) {
    let native = leaf_main(inputs).expect_err(what);
    let refused = refuses(emulate(&elfs().leaf, inputs), what);
    eprintln!(
        "leaf, {what}: native `{}`; the ELF exits with {}",
        native.lines().next().unwrap_or_default(),
        refused.exit_code.unwrap()
    );
}

/// The inputs of a leaf, from its parts.
fn leaf_inputs(
    request: &GuestRequest,
    export: &[u8],
    witness: &LeafWitness,
    salt: &[u8; 32],
) -> Vec<Vec<u8>> {
    leaf_input_elements(salt, request, export, witness).unwrap()
}

#[test]
fn a_leaf_input_the_native_check_refuses_is_refused_by_the_leaf_elf() {
    let case = Case::fixture("Chain", "Priv.target");
    // A leaf that loads public declarations, assumes earlier ones and reports the target.
    let units = 8..case.units.len();
    let (leaf, salt) = (case.leaf(&units), salt_of(&units));
    let honest = case.leaf_input(&leaf, &salt);
    assert!(!leaf.witness.public.is_empty() && !leaf.witness.assumed.is_empty());
    let accepted = emulate(&elfs().leaf, &honest).expect("the honest leaf is accepted");
    assert_eq!(accepted.committed, leaf_main(&honest).unwrap());

    // The inputs as bytes.
    let mut inputs = honest.clone();
    inputs[0].pop();
    leaf_refuses("a salt of 31 bytes", &inputs);
    for (i, what) in [
        (1, "a byte after the request"),
        (3, "a byte after the witness"),
    ] {
        let mut inputs = honest.clone();
        inputs[i].push(0);
        leaf_refuses(what, &inputs);
    }
    let mut inputs = honest.clone();
    inputs.swap(1, 3);
    leaf_refuses("the request and the witness exchanged", &inputs);

    // The request.
    let mut request = case.request.clone();
    request.public_env_root[0] ^= 1;
    leaf_refuses(
        "another public-environment root",
        &leaf_inputs(&request, &leaf.export, &leaf.witness, &salt),
    );

    // The witness.
    let with = |what: &str, change: &dyn Fn(&mut LeafWitness)| {
        let mut witness = leaf.witness.clone();
        change(&mut witness);
        leaf_refuses(
            what,
            &leaf_inputs(&case.request, &leaf.export, &witness, &salt),
        );
    };
    with("a bit flipped in a Merkle path", &|w| {
        let path = w.public.iter_mut().find(|(_, p)| !p.siblings.is_empty());
        path.expect("a path with siblings").1.siblings[0][0] ^= 1;
    });
    with("a public declaration claimed as established", &|w| {
        let (key, _) = w.public.remove(0);
        let absent = NonMembershipProof {
            left: None,
            right: None,
        };
        w.established.push((key, absent));
    });
    with("an established declaration claimed as public", &|w| {
        let (key, _) = w.established.pop().unwrap();
        let path = w.public[0].1.clone();
        w.public.push((key, path));
    });
    with("a declaration with no entry in the witness", &|w| {
        w.established.pop();
    });
    with("a declaration in two lists of the witness", &|w| {
        let key = w.established[0].0.clone();
        w.assumed.push(key);
    });
    with("an entry of the witness for no declaration", &|w| {
        w.assumed.push(name_key_of_str("Priv.nothing"));
    });
    with("nothing established", &|w| {
        let established = std::mem::take(&mut w.established);
        w.assumed
            .extend(established.into_iter().map(|(key, _)| key));
    });
}

/// A proof that checks only if the proof of an earlier private theorem is unfolded. The guests
/// treat a checked theorem as an axiom of its type from then on, so the checker refuses this
/// proof (a panic natively, a failed run in the guest) in one piece as well as cut after the
/// theorem, in a leaf and in the single run. With the theorem stated as a definition the same
/// proof is accepted.
#[test]
fn a_proof_that_unfolds_a_private_theorem_is_refused_by_the_elfs() {
    let case = Case::fixture("Unfold", "Priv.target");
    for (what, units) in [
        ("the whole proof in one leaf", 0..case.units.len()),
        (
            "the leaf after the theorem",
            case.unit_of("Priv.depth_zero")..case.units.len(),
        ),
    ] {
        let inputs = case.leaf_input(&case.leaf(&units), &salt_of(&units));
        leaf_refuses(what, &inputs);
    }
    case.single_native().expect_err("the single run, natively");
    refuses(
        emulate(&elfs().single, &case.single_input()),
        "the single-run ELF",
    );

    let case = Case::fixture("UnfoldDef", "Priv.target");
    let units = 0..case.units.len();
    let inputs = case.leaf_input(&case.leaf(&units), &salt_of(&units));
    emulate(&elfs().leaf, &inputs).expect("the leaf ELF accepts the proof with a definition");
    emulate(&elfs().single, &case.single_input()).expect("and so does the single-run ELF");
}

/// A term nested deeper than the checker's 16-bit counters reach: with the overflow checks of
/// the guest workspace's profile the leaf panics on the overflowing addition, where it would
/// otherwise wrap and misread the term. The leaf ELF is run as a process here, to read what
/// the guest printed.
#[test]
fn a_term_deeper_than_the_checker_counts_panics_in_the_leaf_elf() {
    let case = Case::fixture("Chain", "Priv.target");
    let units = case.units.len() - 1..case.units.len();
    let (leaf, salt) = (case.leaf(&units), salt_of(&units));

    // To the leaf's export, add `Priv.deep`, a theorem whose value is 66,000 nested lambdas.
    let records: Vec<serde_json::Value> = leaf
        .export
        .split(|byte| *byte == b'\n')
        .filter(|line| !line.is_empty())
        .map(|line| serde_json::from_slice(line).unwrap())
        .collect();
    let max = |field: &str| {
        records
            .iter()
            .filter_map(|r| r[field].as_u64())
            .max()
            .unwrap()
    };
    let (name, mut expr) = (max("in") + 1, max("ie") + 1);
    let private = records
        .iter()
        .find(|r| r["str"]["str"] == "Priv" && r["str"]["pre"] == 0)
        .expect("the name Priv")["in"]
        .as_u64()
        .unwrap();
    let theorem = records.iter().rev().find(|r| r["thm"].is_object()).unwrap();
    let ty = theorem["thm"]["type"].as_u64().unwrap();
    let mut export = leaf.export.clone();
    let mut push = |record: serde_json::Value| {
        export.extend_from_slice(record.to_string().as_bytes());
        export.push(b'\n');
    };
    push(serde_json::json!({"in": name, "str": {"pre": private, "str": "deep"}}));
    let mut body = ty;
    for _ in 0..66_000 {
        push(serde_json::json!({
            "ie": expr,
            "lam": {"binderInfo": "default", "body": body, "name": 0, "type": ty}
        }));
        (body, expr) = (expr, expr + 1);
    }
    push(serde_json::json!({
        "thm": {"all": [name], "levelParams": [], "name": name, "type": ty, "value": body}
    }));
    let key = name_key_of_str("Priv.deep");
    let mut witness = leaf.witness.clone();
    let absent = case.tree.non_membership(&key).expect("not a public name");
    witness.established.push((key, absent));

    let inputs = leaf_inputs(&case.request, &export, &witness, &salt);
    let native = leaf_main(&inputs).expect_err("the native check");
    assert!(native.contains("attempt to add with overflow"), "{native}");

    // The leaf ELF as a process, for the guest's own words.
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("deep-term");
    std::fs::create_dir_all(&dir).unwrap();
    let files: Vec<std::path::PathBuf> = inputs
        .iter()
        .enumerate()
        .map(|(i, bytes)| {
            let path = dir.join(format!("input-{i}.bin"));
            std::fs::write(&path, bytes).unwrap();
            path
        })
        .collect();
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_pico-lean-elf"))
        .arg("run")
        .arg(Guest::Leaf.path())
        .args(&files)
        .output()
        .unwrap();
    let said =
        String::from_utf8_lossy(&out.stderr).into_owned() + &String::from_utf8_lossy(&out.stdout);
    assert_eq!(out.status.code(), Some(1), "{said}");
    assert!(said.contains("exit code Some(101)"), "{said}");
    assert!(said.contains("attempt to add with overflow"), "{said}");
}

/// An honest split of the fixture into three leaves, natively: the aggregator's request, and
/// what each leaf ELF run committed.
fn three_leaves() -> (AggRequest, Vec<Vec<u8>>) {
    let case = Case::fixture("Chain", "Priv.target");
    let (checked, committed): (Vec<LeafChecked>, Vec<Vec<u8>>) = case
        .ranges(&[6, 12])
        .iter()
        .map(|units| {
            let (checked, run) = leaf_both_ways(&case, units).expect("an honest leaf");
            (checked, run.committed)
        })
        .unzip();
    (case.agg_request(&checked), committed)
}

#[test]
fn an_aggregator_input_the_native_walk_refuses_is_refused_by_the_aggregator_elf() {
    let elfs = elfs();
    let (honest, _) = three_leaves();
    assert!(!honest.leaves[1].assumed.is_empty() && !honest.leaves[2].assumed.is_empty());
    emulate(&elfs.agg, &[honest.encode()]).expect("the honest request is accepted");

    let refuses_bytes = |what: &str, input: Vec<u8>| {
        let native = agg_main(elfs.leaf_id, &input).expect_err(what);
        let refused = refuses(emulate(&elfs.agg, &[input]), what);
        eprintln!(
            "aggregator, {what}: native `{native}`; the ELF exits with {}",
            refused.exit_code.unwrap()
        );
    };
    let with = |what: &str, change: &dyn Fn(&mut AggRequest)| {
        let mut request = honest.clone();
        change(&mut request);
        refuses_bytes(what, request.encode());
    };
    with("two leaves in the wrong order", &|r| r.leaves.swap(0, 1));
    with("a leaf left out that a later one needs", &|r| {
        r.leaves.remove(0);
    });
    with("a leaf given twice", &|r| {
        let again = r.leaves[0].clone();
        r.leaves.insert(1, again);
    });
    with("no leaf", &|r| r.leaves.clear());
    with("a leaf that establishes nothing", &|r| {
        r.leaves[2].established.clear()
    });
    with("an assumed declaration with another digest", &|r| {
        r.leaves[1].assumed[0].digest[0] ^= 1;
    });
    with("an assumed declaration twice in one list", &|r| {
        let again = r.leaves[1].assumed[0].clone();
        r.leaves[1].assumed.push(again);
    });
    with("the report of the target taken away", &|r| {
        r.leaves.iter_mut().for_each(|leaf| leaf.target = None);
    });
    with("the report pointing at another declaration", &|r| {
        let report = r
            .leaves
            .iter_mut()
            .find_map(|leaf| leaf.target.as_mut())
            .unwrap();
        report.index = report
            .index
            .checked_sub(1)
            .expect("the target is not the first entry");
    });
    with("another target than the one reported", &|r| {
        r.target = "Priv.uses_all".into()
    });
    with(
        "a row of the table of leaf programs that does not exist",
        &|r| r.checker = 1,
    );
    let mut bytes = honest.encode();
    bytes.push(0);
    refuses_bytes("a byte after the request", bytes);
    let mut bytes = honest.encode();
    bytes[3] = 2;
    refuses_bytes("another version of the request", bytes);
}

/// The chain of claims the aggregator ELF commits, for one, two and three leaves: the fold, in
/// order, of (the committed leaf ELF's id, the SHA-256 of what that leaf's run committed). A
/// `main` that skipped, repeated or reordered a claim would end on another digest.
#[test]
fn the_aggregator_elf_claims_each_leaf_once_and_in_order() {
    let elfs = elfs();
    let case = Case::fixture("Chain", "Priv.target");
    for cut in [vec![], vec![9], vec![6, 12]] {
        let (checked, claims): (Vec<LeafChecked>, Vec<Claim>) = case
            .ranges(&cut)
            .iter()
            .map(|units| {
                let (checked, run) = leaf_both_ways(&case, units).expect("an honest leaf");
                let claim = Claim {
                    leaf_id: elfs.leaf_id,
                    record_digest: sha256(&run.committed),
                };
                (checked, claim)
            })
            .unzip();
        let run = emulate(&elfs.agg, &[case.agg_request(&checked).encode()]).unwrap();
        assert_eq!(
            run.deferred_digest,
            fold_claims(&claims),
            "{} leaves",
            claims.len()
        );

        // The digest tells these apart from every other sequence tried here.
        let mut others = vec![claims[..claims.len() - 1].to_vec()];
        others.push([claims.clone(), claims[..1].to_vec()].concat());
        if claims.len() > 1 {
            others.push(claims.iter().rev().cloned().collect());
        }
        let mut other_program = claims.clone();
        other_program[0].leaf_id[7] ^= 1;
        others.push(other_program);
        for other in others {
            assert_ne!(run.deferred_digest, fold_claims(&other));
        }
        eprintln!(
            "{} leaf/leaves: the chain is {:08x?}",
            claims.len(),
            run.deferred_digest
        );
    }
}

/// Lists edited after the leaves ran are not refused by the aggregator when they still tie
/// together, but its claim then names a record no leaf run committed: here the salt of the
/// first leaf. The chain it commits is not the fold of the real leaf runs, so no proof closes.
#[test]
fn a_record_no_leaf_committed_is_claimed_but_backed_by_no_run() {
    let elfs = elfs();
    let (mut request, committed) = three_leaves();
    request.leaves[0].salt[0] ^= 1;
    let run = emulate(&elfs.agg, &[request.encode()]).expect("the lists still tie together");
    let real: Vec<Claim> = committed
        .iter()
        .map(|bytes| Claim {
            leaf_id: elfs.leaf_id,
            record_digest: sha256(bytes),
        })
        .collect();
    assert_ne!(run.deferred_digest, fold_claims(&real));
    let (claimed, _) = agg_main(elfs.leaf_id, &request.encode()).unwrap();
    assert_eq!(run.deferred_digest, fold_claims(&claimed));
    assert_ne!(claimed[0], real[0]);
    assert_eq!(claimed[1..], real[1..]);
}
