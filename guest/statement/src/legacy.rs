//! The single check as it was written before the shared steps of `checker.rs`, kept as a
//! reference. On every fixture export, under several public environments, targets, whitelists
//! and witnesses (honest and tampered), the reference, the check of a decoded witness
//! ([`check_export_binary`](crate::check_export_binary)), the check in steps (`check_unsplit`)
//! and the check the default guest calls, which reads the witness as bytes
//! ([`check_parsed_export_raw_witness`](crate::check_parsed_export_raw_witness)), must do the
//! same thing: return the same statement, return the same error, or panic with the same message.
//!
//! The same cases are given to the leaf check and the aggregator as a split into one leaf that
//! assumes nothing: it must commit the same bytes where the single check commits, and refuse
//! everything the single check refuses, except where sealing a checked theorem changes the
//! verdict, on the fixtures made to show it. The check the leaf guest calls
//! ([`check_parsed_leaf_raw_witness`](crate::check_parsed_leaf_raw_witness)) must do on each of
//! them what [`check_leaf`](crate::check_leaf) does.
//!
//! The exports are the ones committed under `tests/`, and, when the variables are set, every
//! export in `PICO_LEAN_EXPORTS` (written by `tests/scripts/gen_exports.sh`) and
//! `PICO_LEAN_ETHLIB_EXPORTS`.

use std::path::PathBuf;

use nanoda_lib::env::Declar;

use crate::{
    axiom_whitelist_digest,
    canon::{
        encode_export, has_unsafe_marker, name_key_of_str, parse_export_binary, Analysis, Kind,
    },
    checker::check_block_staging,
    checker_id,
    merkle::{verify_membership, verify_non_membership, EnvLeaf, PublicEnvTree},
    AxiomSpec, DetMap, DetSet, Error, GuestRequest, LeafWitness, PublicStatement, PublicWitness,
    FORMAT_VERSION, KERNEL_NAMES, LEAN_EXPORT_FORMAT, NEVER_ADMITTED,
};

/// `check_export_binary` as of the commit before the division into steps. One thing was
/// changed in it since: the verifier challenge left the request and the statement.
pub(crate) fn check_export_binary_reference(
    request: &GuestRequest,
    export_bin: &[u8],
    witness: &PublicWitness,
) -> Result<PublicStatement, Error> {
    // An unsafe or partial record is refused while decoding, before nanoda would exit on it.
    let (mut ef, format) = parse_export_binary(export_bin)?;
    if format != LEAN_EXPORT_FORMAT {
        return Err(Error::Policy("unsupported export format".into()));
    }
    let a = Analysis::new(&ef)?;
    let root = &request.public_env_root;
    let n = witness.leaf_count;

    // Every declaration needs exactly one witness entry, and every entry must be used.
    let mut pub_proofs: DetMap<&[u8], _> = DetMap::default();
    for (k, p) in &witness.public {
        if pub_proofs.insert(k.as_slice(), p).is_some() {
            return Err(Error::Witness("duplicate public entry".into()));
        }
    }
    let mut priv_proofs: DetMap<&[u8], _> = DetMap::default();
    for (k, p) in &witness.private {
        if priv_proofs.insert(k.as_slice(), p).is_some() {
            return Err(Error::Witness("duplicate private entry".into()));
        }
    }
    let mut public = vec![false; a.keys.len()];
    for &(s, e, digest) in &a.units {
        let claimed_public = pub_proofs.contains_key(a.keys[s].as_slice());
        for i in s..e {
            let k = a.keys[i].as_slice();
            if claimed_public {
                let p = pub_proofs
                    .remove(k)
                    .ok_or_else(|| Error::Witness("unit is partly public".into()))?;
                if !verify_membership(root, n, k, &digest, true, p) {
                    return Err(Error::Witness(
                        "a unit claimed public is not a loadable public unit".into(),
                    ));
                }
                public[i] = true;
            } else {
                let p = priv_proofs
                    .remove(k)
                    .ok_or_else(|| Error::Witness("missing witness entry".into()))?;
                if !verify_non_membership(root, n, k, p) {
                    return Err(Error::Witness(
                        "a private declaration's name is in the public environment".into(),
                    ));
                }
            }
        }
    }
    if !pub_proofs.is_empty() || !priv_proofs.is_empty() {
        return Err(Error::Witness("unused witness entries".into()));
    }

    // Axioms and Quot come only from the public environment; public axioms must be whitelisted.
    if request
        .axiom_whitelist
        .iter()
        .any(|w| w.name == NEVER_ADMITTED)
    {
        return Err(Error::Policy("sorryAx in the whitelist".into()));
    }
    let never = name_key_of_str(NEVER_ADMITTED);
    for i in 0..a.keys.len() {
        match a.kinds[i] {
            Kind::Axiom if !public[i] => return Err(Error::Policy("private axiom".into())),
            Kind::Axiom => {
                let ok = a.keys[i] != never
                    && request
                        .axiom_whitelist
                        .iter()
                        .any(|w| w.digest == a.decl_digests[i]);
                if !ok {
                    return Err(Error::Policy("axiom outside the whitelist".into()));
                }
            }
            Kind::Quot if !public[i] => {
                return Err(Error::Policy("private Quot declaration".into()))
            }
            _ => {}
        }
    }
    // Names the kernel treats specially may only come from the public environment.
    let kernel: DetSet<Vec<u8>> = KERNEL_NAMES.iter().map(|s| name_key_of_str(s)).collect();
    for i in 0..a.keys.len() {
        if kernel.contains(&a.keys[i]) && !public[i] {
            return Err(Error::Policy(
                "a kernel-special name is declared privately".into(),
            ));
        }
    }

    check_block_staging(&ef, &a, &public)?;

    // Target: a private theorem, type-checked; its digest is computed before anything changes.
    let t = a
        .find_key(&name_key_of_str(&request.target))
        .ok_or_else(|| Error::Policy("target not found".into()))?;
    if a.kinds[t] != Kind::Theorem || public[t] {
        return Err(Error::Policy("target must be a private theorem".into()));
    }
    let (statement_digest, _) = a.statement(&request.target)?;

    // A public theorem's leaf binds its type, not its proof, and nanoda unfolds theorem values:
    // the prover's proof body is never used. Trusted theorems enter as axioms of the same type.
    for (i, &is_pub) in public.iter().enumerate() {
        if is_pub {
            let (_, d) = ef.declars.get_index_mut(i).unwrap();
            if let Declar::Theorem { info, .. } = d {
                *d = Declar::Axiom { info: *info };
            }
        }
    }
    drop(a);

    // Type-check every private declaration in export order (an inductive checks its block).
    for (i, &is_pub) in public.iter().enumerate() {
        if !is_pub {
            let (_, d) = ef.declars.get_index(i).unwrap();
            ef.check_declar(d);
        }
    }

    Ok(PublicStatement {
        format_version: FORMAT_VERSION,
        checker_id: checker_id(),
        lean_export_format: LEAN_EXPORT_FORMAT.to_string(),
        target: request.target.clone(),
        statement_digest,
        public_env_root: request.public_env_root,
        axiom_whitelist_digest: axiom_whitelist_digest(&request.axiom_whitelist),
    })
}

/// What one run of a check did.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Outcome {
    Committed(Vec<u8>),
    Refused(Error),
    Panicked(String),
}

/// The name of the threads whose panics stay off the test output: a refused proof panics inside
/// nanoda, thousands of times in this file. Panics of any other thread are printed as usual.
pub(crate) const QUIET: &str = "quiet-check";

pub(crate) fn quiet_panics() {
    static ONCE: std::sync::Once = std::sync::Once::new();
    ONCE.call_once(|| {
        let previous = std::panic::take_hook();
        std::panic::set_hook(Box::new(move |info| {
            if std::thread::current().name() != Some(QUIET) {
                previous(info);
            }
        }));
    });
}

/// Run a check on a thread with a deep stack, as the guest has; a panic comes back as its
/// message.
pub(crate) fn run_check(
    f: impl FnOnce() -> Result<PublicStatement, Error> + Send + 'static,
) -> Outcome {
    run_to_bytes(move || f().map(|statement| statement.encode()))
}

/// [`run_check`] for a check that ends in the bytes to commit.
fn run_to_bytes(f: impl FnOnce() -> Result<Vec<u8>, Error> + Send + 'static) -> Outcome {
    quiet_panics();
    let thread = std::thread::Builder::new()
        .name(QUIET.into())
        .stack_size(256 << 20)
        .spawn(f)
        .unwrap();
    match thread.join() {
        Ok(Ok(bytes)) => Outcome::Committed(bytes),
        Ok(Err(e)) => Outcome::Refused(e),
        Err(panic) => Outcome::Panicked(
            panic
                .downcast_ref::<String>()
                .cloned()
                .or_else(|| panic.downcast_ref::<&str>().map(|s| s.to_string()))
                .unwrap_or_default(),
        ),
    }
}

/// Every fixture export: the committed ones, then those of the two optional directories.
pub(crate) fn fixture_exports() -> Vec<PathBuf> {
    let mut dirs = vec![
        PathBuf::from(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/upstream")),
        PathBuf::from(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/split")),
    ];
    for var in ["PICO_LEAN_EXPORTS", "PICO_LEAN_ETHLIB_EXPORTS"] {
        dirs.extend(std::env::var_os(var).map(PathBuf::from));
    }
    let mut files = Vec::new();
    for d in dirs {
        let Ok(entries) = std::fs::read_dir(&d) else {
            continue;
        };
        let mut here: Vec<PathBuf> = entries
            .flatten()
            .map(|e| e.path())
            .filter(|p| p.extension().is_some_and(|x| x == "ndjson"))
            .collect();
        here.sort();
        files.extend(here);
    }
    files
}

/// A stand-in public environment over the units `public` selects, with axiom bits against `w`.
fn tree_of(a: &Analysis, w: &[AxiomSpec], public: impl Fn(usize) -> bool) -> PublicEnvTree {
    let clean = a.axiom_clean_units(w);
    let mut leaves = Vec::new();
    for (u, &(s, e, digest)) in a.units.iter().enumerate() {
        if public(u) {
            leaves.extend((s..e).map(|i| EnvLeaf {
                name: a.names[i].clone(),
                key: a.keys[i].clone(),
                digest,
                axioms_ok: clean[u],
            }));
        }
    }
    PublicEnvTree::new(leaves).unwrap()
}

/// A witness for any export and tree: a unit with a name in the tree is claimed public, whether
/// or not it can be loaded, so that the check itself has to refuse it.
fn lenient_witness(a: &Analysis, tree: &PublicEnvTree) -> PublicWitness {
    let mut w = PublicWitness {
        leaf_count: tree.len(),
        ..Default::default()
    };
    for &(s, e, _) in &a.units {
        let public = a.keys[s..e].iter().any(|k| tree.get(k).is_some());
        for k in a.keys[s..e].iter().cloned() {
            match (public, tree.membership(&k), tree.non_membership(&k)) {
                (true, Some(p), _) => w.public.push((k, p)),
                (_, _, Some(p)) => w.private.push((k, p)),
                (false, Some(p), None) => w.public.push((k, p)),
                _ => unreachable!(),
            }
        }
    }
    w
}

/// The cases for one export: (request, witness) pairs to give to both checks.
fn cases(a: &Analysis, large: bool) -> Vec<(GuestRequest, PublicWitness)> {
    let n_units = a.units.len();
    // The rank of each unit in export order, for environments cut by position.
    let mut order: Vec<usize> = (0..n_units).collect();
    order.sort_by_key(|&u| a.units[u].0);
    let mut rank = vec![0; n_units];
    for (pos, &u) in order.iter().enumerate() {
        rank[u] = pos;
    }
    // Names of the samples' own namespaces: the declarations a prover would call private.
    let sample_name = |i: usize| {
        let n = &a.names[i];
        ["Foo.", "Bar.", "Priv.", "Evil.", "Staged.", "_private."]
            .iter()
            .any(|p| n.starts_with(p))
            || ["T", "U", "K", "Box", "A", "B"].contains(&n.split('.').next().unwrap())
    };
    let sample_unit = |u: usize| (a.units[u].0..a.units[u].1).any(sample_name);
    let default_axioms: Vec<AxiomSpec> = ["propext", "Classical.choice", "Quot.sound"]
        .iter()
        .filter_map(|name| {
            let i = a.find_key(&name_key_of_str(name))?;
            (a.kinds[i] == Kind::Axiom).then(|| AxiomSpec {
                name: name.to_string(),
                digest: a.decl_digests[i],
            })
        })
        .collect();

    // Public environments: everything outside the samples' namespaces; all but the last three
    // units; and for small exports also none, the first half, and everything.
    type Rule<'x> = Box<dyn Fn(usize) -> bool + 'x>;
    let mut rules: Vec<Rule> = vec![
        Box::new(|u| !sample_unit(u)),
        Box::new(|u| rank[u] + 3 < n_units),
    ];
    if !large {
        rules.push(Box::new(|_| false));
        rules.push(Box::new(|u| rank[u] < n_units / 2));
        rules.push(Box::new(|_| true));
    }

    let theorems: Vec<usize> = (0..a.keys.len())
        .filter(|&i| a.kinds[i] == Kind::Theorem)
        .collect();
    let mut targets: Vec<String> = Vec::new();
    targets.extend(theorems.last().map(|&i| a.names[i].clone()));
    targets.push("No.such.name".into());
    if !large {
        targets.extend(theorems.first().map(|&i| a.names[i].clone()));
        let sample = theorems.iter().rev().find(|&&i| sample_name(i));
        targets.extend(sample.map(|&i| a.names[i].clone()));
        let other = (0..a.keys.len()).find(|&i| a.kinds[i] != Kind::Theorem);
        targets.extend(other.map(|i| a.names[i].clone()));
    }
    let mut seen = std::collections::HashSet::new();
    targets.retain(|t| seen.insert(t.clone()));

    let mut whitelists = vec![default_axioms.clone()];
    if !large {
        whitelists.push(Vec::new());
        let mut with_sorry = default_axioms.clone();
        with_sorry.push(AxiomSpec {
            name: NEVER_ADMITTED.into(),
            digest: [0; 32],
        });
        whitelists.push(with_sorry);
    }

    let mut out = Vec::new();
    for rule in &rules {
        let tree = tree_of(a, &default_axioms, rule);
        let honest = lenient_witness(a, &tree);
        let mut witnesses = vec![honest.clone()];
        // Tampered: a private entry dropped; and for small exports a private entry twice, a
        // private entry moved to the public list with a borrowed path, a public entry twice, a
        // public entry dropped, an empty tree claimed.
        if let Some(last) = honest.private.last().cloned() {
            let mut w = honest.clone();
            w.private.pop();
            witnesses.push(w);
            if !large {
                let mut w = honest.clone();
                w.private.push(last.clone());
                witnesses.push(w);
                if let Some((_, path)) = honest.public.first().cloned() {
                    let mut w = honest.clone();
                    w.private.pop();
                    w.public.push((last.0.clone(), path));
                    witnesses.push(w);
                }
            }
        }
        if !large {
            if let Some(first) = honest.public.first().cloned() {
                let mut w = honest.clone();
                w.public.push(first);
                witnesses.push(w);
                let mut w = honest.clone();
                w.public.remove(0);
                witnesses.push(w);
            }
            let mut w = honest.clone();
            w.leaf_count = 0;
            witnesses.push(w);
        }
        for (wi, w) in witnesses.iter().enumerate() {
            for (ti, target) in targets.iter().enumerate() {
                for (li, whitelist) in whitelists.iter().enumerate() {
                    // Targets and whitelists are varied under the honest witness only: a
                    // tampered witness is refused before either is looked at.
                    if wi > 0 && (ti > 0 || li > 0) {
                        continue;
                    }
                    out.push((
                        GuestRequest {
                            target: target.clone(),
                            axiom_whitelist: whitelist.clone(),
                            public_env_root: tree.root(),
                        },
                        w.clone(),
                    ));
                }
            }
        }
    }
    out
}

/// The witness of a split into one leaf: every private declaration established, none assumed.
fn one_leaf_witness(witness: &PublicWitness) -> LeafWitness {
    LeafWitness {
        leaf_count: witness.leaf_count,
        public: witness.public.clone(),
        assumed: Vec::new(),
        established: witness.private.clone(),
    }
}

const LEAF_SALT: [u8; 32] = [9; 32];

/// The same input as a split into one leaf; then the aggregator over that one leaf.
fn one_leaf(
    request: &GuestRequest,
    export_bin: &[u8],
    witness: &PublicWitness,
) -> Result<PublicStatement, Error> {
    let leaf = crate::check_leaf(request, export_bin, &one_leaf_witness(witness), &LEAF_SALT)?;
    let programs = [crate::LeafProgram {
        leaf_id: [1; 8],
        checker_id: crate::checker_id_split(),
    }];
    let request = crate::AggRequest::from_leaves(0, request, &[leaf]);
    let mut statement = crate::aggregate(&programs, &request)?.statement;
    // The aggregator commits the split checker's identity; the single run's is put back so
    // that the rest compares bytes.
    assert_eq!(statement.checker_id, crate::checker_id_split());
    statement.checker_id = checker_id();
    Ok(statement)
}

/// Whether the one-leaf split did what the unsplit check did. Committed bytes must be equal
/// (apart from the checker identity, which [`one_leaf`] puts back). A
/// refusal must be a refusal, with the same error or panic, except where the two differ by
/// design: the target is required by the unsplit check before it type-checks anything, and by
/// the aggregator after the leaf has; and the private list is called the established list.
fn as_one_leaf(unsplit: &Outcome, leaf: &Outcome) -> bool {
    let about_the_target = |e: &Error| {
        matches!(e, Error::Policy(m) if m == "target not found"
            || m == "target must be a private theorem")
    };
    match (unsplit, leaf) {
        (Outcome::Committed(a), Outcome::Committed(b)) => a == b,
        (Outcome::Committed(_), _) | (_, Outcome::Committed(_)) => false,
        (Outcome::Refused(e), _) if about_the_target(e) => true,
        (Outcome::Refused(Error::Witness(m)), Outcome::Refused(Error::Witness(l)))
            if m == "duplicate private entry" =>
        {
            l == "duplicate established entry"
        }
        (a, b) => a == b,
    }
}

const PROBE_FILE: &str = "PICO_LEAN_PROBE_EXPORT";

/// Decodes the export named by `PICO_LEAN_PROBE_EXPORT`, in a process of its own: see
/// [`decoding_ends_the_process`].
#[test]
#[ignore = "run by the_check_in_steps_does_what_the_check_did, once per export"]
fn probe_one_export() {
    // Nothing to do unless the test that runs it names an export.
    let Some(file) = std::env::var_os(PROBE_FILE) else {
        return;
    };
    let text = std::fs::read(file).unwrap();
    if let Ok(bin) = encode_export(&text) {
        let _ = parse_export_binary(&bin);
    }
}

/// nanoda's parser ends the process on some records (a repeated table entry, an `mdata`
/// expression), in the guest as here. That happens while the export is decoded, which is the
/// first thing either check does, with the same bytes. Such an export cannot be given to a
/// check inside the test process; decoding it in a child shows which ones they are.
fn decoding_ends_the_process(path: &std::path::Path) -> bool {
    let status = std::process::Command::new(std::env::current_exe().unwrap())
        .args(["legacy::probe_one_export", "--exact", "--ignored"])
        .env(PROBE_FILE, path)
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .status()
        .unwrap();
    !status.success()
}

/// What sealing a checked theorem does to a proof the single check accepted or refused by a
/// type error.
#[derive(Clone, Copy)]
enum Sealing {
    /// The single check accepted it by unfolding a private theorem's proof; a leaf refuses it.
    Refuses,
    /// The single check refused it with that proof unfolded; with the theorem an axiom a leaf
    /// passes it.
    Accepts,
}

/// The exports on which a leaf, which seals, ends otherwise than the single check.
const SEALING_CHANGES: [(&str, Sealing); 2] = [
    ("Unfold.ndjson", Sealing::Refuses),
    ("W.ndjson", Sealing::Accepts),
];

/// Every check on one export; returns (cases, committed, refused, panicked, ended the process).
fn compare_on(path: &std::path::Path) -> [usize; 5] {
    if decoding_ends_the_process(path) {
        return [1, 0, 0, 0, 1];
    }
    let text = std::fs::read(path).unwrap();
    let name = path.file_name().unwrap().to_string_lossy().into_owned();
    let by_design = SEALING_CHANGES
        .iter()
        .find(|(file, _)| *file == name)
        .map(|(_, change)| *change);
    let changed = std::cell::Cell::new(0);
    let both = |req: GuestRequest, bin: Vec<u8>, w: PublicWitness| {
        let (r2, b2, w2) = (req.clone(), bin.clone(), w.clone());
        let (r3, b3, w3) = (req.clone(), bin.clone(), w.clone());
        let (r4, b4, w4) = (req.clone(), bin.clone(), w.clone());
        let (r5, b5, w5) = (req.clone(), bin.clone(), w.clone());
        let (r6, b6, w6) = (req.clone(), bin.clone(), w.clone());
        let (r7, b7, w7) = (req.clone(), bin.clone(), w.clone());
        // The check in steps, with a checked theorem left a theorem, is the old check.
        let old = run_check(move || check_export_binary_reference(&req, &bin, &w));
        let steps = run_check(move || crate::checker::check_unsplit(&r2, &b2, &w2, false, |_| {}));
        assert_eq!(old, steps, "{name}");
        // So is the check of a decoded witness.
        let decoded = run_check(move || crate::check_export_binary(&r3, &b3, &w3));
        assert_eq!(old, decoded, "{name}");
        // So is the check the default guest calls, which reads the witness as bytes.
        let guest = run_check(move || {
            let (ef, format) = parse_export_binary(&b5)?;
            crate::check_parsed_export_raw_witness(&r5, ef, &format, crate::encode_witness(&w5))
        });
        assert_eq!(old, guest, "{name}: the single-run guest's check");
        // The check the leaf guest calls does what `check_leaf` does.
        let (w6, w7) = (one_leaf_witness(&w6), one_leaf_witness(&w7));
        let decoded = run_to_bytes(move || {
            crate::check_leaf(&r6, &b6, &w6, &LEAF_SALT).map(|leaf| leaf.record.encode().to_vec())
        });
        let guest = run_to_bytes(move || {
            let (ef, format) = parse_export_binary(&b7)?;
            let witness = crate::encode_leaf_witness(&w7);
            crate::check_parsed_leaf_raw_witness(&r7, ef, &format, witness, &LEAF_SALT)
                .map(|record| record.encode().to_vec())
        });
        assert_eq!(decoded, guest, "{name}: the leaf guest's check");
        // One leaf seals a checked theorem. That changes the verdict on a proof that unfolds
        // a private theorem's proof, in the two known ways, and on nothing else: every other
        // case ends as the single check did.
        let leaf = run_check(move || one_leaf(&r4, &b4, &w4));
        match (&old, &leaf, by_design) {
            (Outcome::Committed(_), Outcome::Panicked(_), Some(Sealing::Refuses))
            | (Outcome::Panicked(_), Outcome::Committed(_), Some(Sealing::Accepts)) => {
                changed.set(changed.get() + 1)
            }
            _ => assert!(
                as_one_leaf(&old, &leaf),
                "{name}: single {old:?}, one leaf {leaf:?}"
            ),
        }
        old
    };
    // An export the host's encoder refuses never reaches a guest.
    let Ok(bin) = encode_export(&text) else {
        return [0; 5];
    };
    // The NDJSON parser ends the process on an unsafe record; the binary decoder refuses it.
    let analysis = if has_unsafe_marker(&text) {
        None
    } else {
        parse_export_binary(&bin)
            .ok()
            .and_then(|(ef, _)| Analysis::new(&ef).ok())
    };
    let Some(a) = analysis else {
        let blank = GuestRequest {
            target: "A.b".into(),
            axiom_whitelist: vec![],
            public_env_root: [0; 32],
        };
        let o = both(blank, bin, PublicWitness::default());
        assert!(matches!(o, Outcome::Refused(_)), "{name}: {o:?}");
        return [1, 0, 1, 0, 0];
    };
    let large = text.len() > 1 << 20;
    let mut counts = [0; 5];
    for (req, w) in cases(&a, large) {
        counts[0] += 1;
        match both(req, bin.clone(), w) {
            Outcome::Committed(_) => counts[1] += 1,
            Outcome::Refused(_) => counts[2] += 1,
            Outcome::Panicked(_) => counts[3] += 1,
        }
    }
    // A fixture listed for what sealing changes has a case in which it does.
    assert_eq!(by_design.is_some(), changed.get() > 0, "{name}");
    counts
}

/// The division into steps changed nothing the check does, the checks the guests call do the
/// same on the witness as bytes, and sealing in a leaf changes the verdict only on the fixtures
/// made to show it ([`SEALING_CHANGES`]).
#[test]
fn the_check_in_steps_does_what_the_check_did() {
    let files = fixture_exports();
    assert!(files.len() >= 15, "the committed fixtures are missing");
    let next = std::sync::atomic::AtomicUsize::new(0);
    let total = std::sync::Mutex::new([0usize; 5]);
    let workers = std::thread::available_parallelism()
        .map_or(4, |n| n.get())
        .min(16);
    std::thread::scope(|s| {
        for _ in 0..workers {
            s.spawn(|| loop {
                let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                let Some(path) = files.get(i) else { break };
                let c = compare_on(path);
                let mut t = total.lock().unwrap();
                (0..5).for_each(|k| t[k] += c[k]);
            });
        }
    });
    let t = total.into_inner().unwrap();
    eprintln!(
        "{} exports, {} cases: {} committed, {} refused, {} panicked, {} ended the process \
         while decoding; the checks agree on all",
        files.len(),
        t[0],
        t[1],
        t[2],
        t[3],
        t[4]
    );
    // Each kind of outcome occurs, on the committed fixtures alone.
    assert!(t[1] > 0 && t[2] > 0 && t[3] > 0, "{t:?}");
}
