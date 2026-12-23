//! Public-environment builder and pruner on real Lean exports.
//!
//! Set `PICO_LEAN_EXPORTS` to a directory holding the T1/T2 exports (`T1-solution.ndjson`, ...);
//! the tests skip when it is unset. The "library" is the solution export minus the sample's own
//! namespace, so the prover's declarations are exactly the private ones.

use std::path::PathBuf;

use pico_lean_statement::{
    canon::Analysis,
    checker::check_export,
    name_key_of_str, parse_export,
    pubenv::{
        build_public_env_with, prune_for_guest, verify_membership, verify_non_membership, EnvLeaf,
        PublicEnvTree,
    },
    GuestRequest,
};

fn export(name: &str) -> Option<Vec<u8>> {
    let dir = std::env::var_os("PICO_LEAN_EXPORTS")
        .expect("set PICO_LEAN_EXPORTS to the directory tests/scripts/gen_exports.sh wrote");
    let dir = PathBuf::from(dir);
    Some(std::fs::read(dir.join(name)).unwrap_or_else(|e| panic!("{name}: {e}")))
}

fn is_sample_name(name: &str, ns: &str) -> bool {
    name.split('.').any(|c| c == ns)
}

/// Library tree: every leaf of the solution export outside the sample namespace.
fn library(solution: &[u8], ns: &str) -> (PublicEnvTree, Vec<pico_lean_statement::AxiomSpec>) {
    let env = build_public_env_with(solution, None, false).unwrap();
    let leaves: Vec<EnvLeaf> = env
        .tree
        .leaves()
        .iter()
        .filter(|l| !is_sample_name(&l.name, ns))
        .cloned()
        .collect();
    (PublicEnvTree::new(leaves).unwrap(), env.whitelist)
}

#[test]
#[ignore = "needs PICO_LEAN_EXPORTS"]
fn root_is_deterministic_and_blocks_share_one_digest() {
    let Some(e) = export("T1-solution.ndjson") else {
        return;
    };
    let a = build_public_env_with(&e, None, false).unwrap();
    let b = build_public_env_with(&e, None, false).unwrap();
    assert_eq!(a.tree.root(), b.tree.root());
    // One leaf per declaration.
    let decls = Analysis::new(&parse_export(&e).unwrap())
        .unwrap()
        .keys
        .len();
    assert_eq!(a.tree.len() as usize, decls);
    // Nat's block: the type, both constructors and the recursor carry the same unit digest.
    let get = |n: &str| a.tree.get(&name_key_of_str(n)).unwrap().clone();
    let nat = get("Nat");
    for m in ["Nat.zero", "Nat.succ", "Nat.rec"] {
        assert_eq!(get(m).digest, nat.digest, "{m}");
    }
    assert!(nat.axioms_ok);
}

#[test]
#[ignore = "needs PICO_LEAN_EXPORTS"]
fn unclean_leaves_stay_in_the_tree() {
    // sorryAx is never admitted; it and the helper proved with it stay as unloadable leaves, so
    // their names cannot be reused privately.
    let Some(e) = export("T1-sorryhelper.ndjson") else {
        return;
    };
    let env = build_public_env_with(&e, None, false).unwrap();
    let get = |n: &str| env.tree.get(&name_key_of_str(n)).unwrap().clone();
    assert!(!get("sorryAx").axioms_ok);
    assert!(!get("Foo.my_add_comm").axioms_ok);
    assert!(get("Nat.add").axioms_ok);
    assert!(env
        .stats
        .unclean_units
        .iter()
        .any(|(_, roots)| roots.iter().any(|r| r == "sorryAx")));
}

#[test]
#[ignore = "needs PICO_LEAN_EXPORTS"]
fn membership_and_non_membership_verify_and_reject_tampering() {
    let Some(e) = export("T2-solution.ndjson") else {
        return;
    };
    let env = build_public_env_with(&e, None, false).unwrap();
    let t = &env.tree;
    let root = t.root();
    let n = t.len();
    for l in t.leaves().iter().step_by(7) {
        let p = t.membership(&l.key).unwrap();
        assert!(verify_membership(
            &root,
            n,
            &l.key,
            &l.digest,
            l.axioms_ok,
            &p
        ));
        assert!(!verify_membership(
            &root,
            n,
            &l.key,
            &l.digest,
            !l.axioms_ok,
            &p
        ));
        let mut bad = p.clone();
        bad.index ^= 1;
        assert!(!verify_membership(
            &root,
            n,
            &l.key,
            &l.digest,
            l.axioms_ok,
            &bad
        ));
    }
    // Names below the first, between two, and above the last leaf.
    let first = &t.leaves()[0].key;
    let missing = [
        vec![0u8],
        name_key_of_str("Nat.zzzz_not_there"),
        vec![0xff; 4],
    ];
    for k in &missing {
        assert!(k < first || t.get(k).is_none());
        let p = t.non_membership(k).unwrap();
        assert!(verify_non_membership(&root, n, k, &p));
    }
    // A present name has no non-membership proof; one borrowed from another key fails.
    let nat = name_key_of_str("Nat.succ");
    assert!(t.non_membership(&nat).is_none());
    let borrowed = t
        .non_membership(&name_key_of_str("Nat.zzzz_not_there"))
        .unwrap();
    assert!(!verify_non_membership(&root, n, &nat, &borrowed));
    // Non-adjacent neighbours fail.
    let mut gap = borrowed.clone();
    if let (Some(l), Some(_)) = (&gap.left, &gap.right) {
        let far = t.leaves().len() as u64 - 1;
        let k = &t.leaves()[far as usize];
        let far_proof = t.membership(&k.key).unwrap();
        let mut r = l.clone();
        r.key = k.key.clone();
        r.digest = k.digest;
        r.axioms_ok = k.axioms_ok;
        r.proof = far_proof;
        gap.right = Some(r);
        assert!(!verify_non_membership(
            &root,
            n,
            &name_key_of_str("Nat.zzzz_not_there"),
            &gap
        ));
    }
}

fn prune_and_check(sample: &str, ns: &str, target: &str) {
    let Some(sol) = export(&format!("{sample}-solution.ndjson")) else {
        return;
    };
    let (tree, whitelist) = library(&sol, ns);
    let pruned = prune_for_guest(&sol, &tree).unwrap();
    let (w, n) = (&pruned.witness, pruned.export.len());
    eprintln!(
        "{sample}: {} -> {n} bytes, {} public and {} private names",
        sol.len(),
        w.public.len(),
        w.private.len()
    );
    assert!(n < sol.len());
    assert!(!w.private.is_empty() && !w.public.is_empty());
    let req = GuestRequest {
        target: target.into(),
        axiom_whitelist: whitelist,
        public_env_root: tree.root(),
    };
    let st = check_export(&req, &pruned.export, &pruned.witness).unwrap();
    assert_eq!(st.public_env_root, tree.root());
}

#[test]
#[ignore = "needs PICO_LEAN_EXPORTS"]
fn pruned_t1_passes_the_guest_check() {
    prune_and_check("T1", "Foo", "Foo.my_add_comm");
}

#[test]
#[ignore = "needs PICO_LEAN_EXPORTS"]
fn pruned_t2_passes_the_guest_check() {
    prune_and_check("T2", "Bar", "Bar.sumList_reverse");
}

#[test]
#[ignore = "needs PICO_LEAN_EXPORTS"]
fn prune_refuses_unclean_public_dependencies() {
    // Library that declares sorryAx: it is an unloadable leaf, so the host refuses up front.
    let (Some(sol), Some(bad)) = (
        export("T1-solution.ndjson"),
        export("T1-sorryhelper.ndjson"),
    ) else {
        return;
    };
    let (tree, _) = library(&bad, "Foo");
    let err = prune_for_guest(&bad, &tree)
        .err()
        .expect("must refuse")
        .to_string();
    assert!(err.contains("sorryAx"), "{err}");
    // Library without sorryAx: it becomes a private axiom, which the guest check rejects.
    let (tree, whitelist) = library(&sol, "Foo");
    let pruned = prune_for_guest(&bad, &tree).unwrap();
    let req = GuestRequest {
        target: "Foo.my_add_comm".into(),
        axiom_whitelist: whitelist,
        public_env_root: tree.root(),
    };
    assert!(check_export(&req, &pruned.export, &pruned.witness).is_err());
}

#[test]
#[ignore = "needs PICO_LEAN_EXPORTS"]
fn library_from_another_export_still_matches() {
    // The exporter shares expressions up to binder info, so the same declaration can carry
    // different binder info in different exports; digests must not depend on it.
    let (Some(lib), Some(sol)) = (export("T2-solution.ndjson"), export("T1-solution.ndjson"))
    else {
        return;
    };
    let (tree, _) = library(&lib, "Bar");
    let (_, whitelist) = library(&sol, "Foo");
    let pruned = prune_for_guest(&sol, &tree).unwrap();
    let req = GuestRequest {
        target: "Foo.my_add_comm".into(),
        axiom_whitelist: whitelist,
        public_env_root: tree.root(),
    };
    check_export(&req, &pruned.export, &pruned.witness).unwrap();
}
