//! Native tests on the T1/T2 exports. Set `PICO_LEAN_EXPORTS` to the directory holding
//! `T1-solution.ndjson` etc. (`tests/scripts/gen_exports.sh` writes them); tests that need them
//! skip when it is unset.

use super::*;
use crate::{
    canon::{encode_export, name_key_of_str, parse_export, parse_export_binary, Analysis, Kind},
    merkle::{verify_non_membership, EnvLeaf, PublicEnvTree},
};

fn exports_dir() -> Option<std::path::PathBuf> {
    let p = std::path::PathBuf::from(std::env::var_os("PICO_LEAN_EXPORTS")?);
    p.join("T1-solution.ndjson").exists().then_some(p)
}

fn load(name: &str) -> Option<Vec<u8>> {
    exports_dir().map(|d| std::fs::read(d.join(format!("{name}.ndjson"))).unwrap())
}

/// The digest of `target`'s statement in an NDJSON export.
fn statement_digest(export_ndjson: &[u8], target: &str) -> Result<Digest32, Error> {
    let ef = parse_export(export_ndjson)?;
    Ok(Analysis::new(&ef)?.statement(target)?.0)
}

/// nanoda recurses deeply; run on a big stack, as the guest does.
fn big_stack<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(f)
        .unwrap()
        .join()
        .unwrap()
}

fn is_private_name(n: &str) -> bool {
    n.starts_with("Foo.") || n.starts_with("Bar.") || n.starts_with("_private.")
}

/// A stand-in public environment: every unit of `export` with no private-looking member and
/// none of `exclude`, with axiom bits against `w`.
fn tree_from(export: &[u8], w: &[AxiomSpec], exclude: &[&str]) -> PublicEnvTree {
    let ef = parse_export(export).unwrap();
    let a = Analysis::new(&ef).unwrap();
    let clean = a.axiom_clean_units(w);
    let mut leaves = Vec::new();
    for (u, &(s, e, digest)) in a.units.iter().enumerate() {
        if (s..e).any(|i| is_private_name(&a.names[i]) || exclude.contains(&a.names[i].as_str())) {
            continue;
        }
        for i in s..e {
            leaves.push(EnvLeaf {
                name: a.names[i].clone(),
                key: a.keys[i].clone(),
                digest,
                axioms_ok: clean[u],
            });
        }
    }
    PublicEnvTree::new(leaves).unwrap()
}

struct Fixture {
    target: &'static str,
    w: Vec<AxiomSpec>,
    tree: PublicEnvTree,
    challenge: Vec<u8>,
}

fn fixture(t: &str) -> Option<Fixture> {
    let solution = load(&format!("{t}-solution"))?;
    let w = axiom_whitelist_from(&solution, &["propext", "Quot.sound"]).unwrap();
    Some(Fixture {
        target: if t == "T1" {
            "Foo.my_add_comm"
        } else {
            "Bar.sumList_reverse"
        },
        tree: tree_from(&solution, &w, &[]),
        w,
        challenge: load(&format!("{t}-challenge"))?,
    })
}

fn request(f: &Fixture) -> GuestRequest {
    GuestRequest {
        target: f.target.into(),
        axiom_whitelist: f.w.clone(),
        public_env_root: f.tree.root(),
        verifier_challenge: [7; 32],
    }
}

fn run(f: &Fixture, export: Vec<u8>) -> Result<PublicStatement, Error> {
    let w = build_witness(&f.tree, &export)?;
    let req = request(f);
    big_stack(move || check_export(&req, &export, &w))
}

#[test]
fn statement_digest_matches_between_challenge_and_solution() {
    for t in ["T1", "T2"] {
        let Some(f) = fixture(t) else { return };
        let sol = statement_digest(&load(&format!("{t}-solution")).unwrap(), f.target).unwrap();
        let chal = statement_digest(&f.challenge, f.target).unwrap();
        let wrong = statement_digest(&load(&format!("{t}-wrongstmt")).unwrap(), f.target).unwrap();
        assert_eq!(sol, chal, "{t}");
        assert_ne!(sol, wrong, "{t}");
        assert_eq!(
            chal,
            statement_digest(&f.challenge, f.target).unwrap(),
            "{t} deterministic"
        );
    }
}

#[test]
fn solutions_check_and_commit_the_expected_bytes() {
    for t in ["T1", "T2"] {
        let Some(f) = fixture(t) else { return };
        let got = run(&f, load(&format!("{t}-solution")).unwrap()).unwrap();
        let want = PublicStatement::expected(&f.challenge, f.target, f.tree.root(), &f.w, [7; 32])
            .unwrap();
        assert_eq!(got.encode(), want.encode(), "{t}");
        assert_eq!(PublicStatement::decode(&got.encode()).unwrap(), got);
    }
}

#[test]
fn wrong_statement_checks_but_commits_other_bytes() {
    let Some(f) = fixture("T1") else { return };
    let got = run(&f, load("T1-wrongstmt").unwrap()).unwrap();
    let want =
        PublicStatement::expected(&f.challenge, f.target, f.tree.root(), &f.w, [7; 32]).unwrap();
    assert_ne!(got.encode(), want.encode());
}

#[test]
fn negative_variants_are_rejected() {
    for t in ["T1", "T2"] {
        let Some(f) = fixture(t) else { return };
        for v in ["sorryhelper", "axiom", "nativedecide"] {
            let r = run(&f, load(&format!("{t}-{v}")).unwrap());
            assert!(
                matches!(r, Err(Error::Policy(_)) | Err(Error::Witness(_))),
                "{t}-{v}: {r:?}"
            );
        }
    }
}

/// A public unit whose proof uses a non-whitelisted axiom cannot be loaded. Quot.sound is
/// left out of the whitelist, so units depending on it get axioms_ok = false.
#[test]
fn unclean_public_unit_is_not_loadable() {
    let Some(mut f) = fixture("T1") else { return };
    let solution = load("T1-solution").unwrap();
    let w = axiom_whitelist_from(&solution, &["propext"]).unwrap();
    f.tree = tree_from(&solution, &w, &[]);
    f.w = w;
    assert!(run(&f, solution).is_err());
}

/// The target may not be taken from the public environment.
#[test]
fn public_target_is_rejected() {
    let Some(f) = fixture("T1") else { return };
    let solution = load("T1-solution").unwrap();
    let ef = parse_export(&solution).unwrap();
    let a = Analysis::new(&ef).unwrap();
    // Put every unit, target included, into the tree.
    let leaves = (0..a.keys.len())
        .map(|i| EnvLeaf {
            name: a.names[i].clone(),
            key: a.keys[i].clone(),
            digest: a.unit_digest(i),
            axioms_ok: true,
        })
        .collect();
    let tree = PublicEnvTree::new(leaves).unwrap();
    let w = build_witness(&tree, &solution).unwrap();
    let req = GuestRequest {
        target: f.target.into(),
        axiom_whitelist: f.w.clone(),
        public_env_root: tree.root(),
        verifier_challenge: [7; 32],
    };
    let r = big_stack(move || check_export(&req, &solution, &w));
    assert!(matches!(r, Err(Error::Policy(_))), "{r:?}");
}

/// A kernel-special name (Nat.gcd's whole Nat block here: `Nat`) may not be private.
#[test]
fn private_kernel_name_is_rejected() {
    let Some(mut f) = fixture("T1") else { return };
    let solution = load("T1-solution").unwrap();
    f.tree = tree_from(&solution, &f.w, &["Nat"]);
    let r = run(&f, solution);
    assert!(matches!(r, Err(Error::Policy(_))), "{r:?}");
}

/// Claiming a private unit public, a partly public block, or dropping entries fails.
#[test]
fn witness_tampering_is_rejected() {
    let Some(f) = fixture("T1") else { return };
    let solution = load("T1-solution").unwrap();
    let good = build_witness(&f.tree, &solution).unwrap();
    let req = request(&f);

    // Move one private entry to the public list with a borrowed proof.
    let mut w = good.clone();
    let (k, _) = w.private.pop().unwrap();
    let borrowed = w.public[0].1.clone();
    w.public.push((k, borrowed));
    assert!(check_export(&req, &solution, &w).is_err());

    // Drop one public entry of an inductive block (partly public block).
    let ef = parse_export(&solution).unwrap();
    let a = Analysis::new(&ef).unwrap();
    let ctor = (0..a.keys.len())
        .find(|&i| {
            a.kinds[i] == Kind::Constructor && good.public.iter().any(|(k, _)| *k == a.keys[i])
        })
        .unwrap();
    let mut w = good.clone();
    w.public.retain(|(k, _)| *k != a.keys[ctor]);
    assert!(check_export(&req, &solution, &w).is_err());

    // Unused extra entry.
    let mut w = good.clone();
    w.private.push((
        name_key_of_str("Zzz.unused"),
        f.tree
            .non_membership(&name_key_of_str("Zzz.unused"))
            .unwrap(),
    ));
    assert!(check_export(&req, &solution, &w).is_err());
}

/// Non-membership needs adjacent leaves; ends are handled by index 0 / last.
#[test]
fn non_membership_requires_adjacent_leaves() {
    let mk = |s: &str| EnvLeaf {
        name: s.into(),
        key: name_key_of_str(s),
        digest: [s.len() as u8; 32],
        axioms_ok: true,
    };
    let tree = PublicEnvTree::new(vec![mk("b"), mk("d"), mk("f"), mk("h"), mk("j")]).unwrap();
    let root = tree.root();
    for probe in ["a", "c", "e", "z"] {
        let k = name_key_of_str(probe);
        let p = tree.non_membership(&k).unwrap();
        assert!(verify_non_membership(&root, tree.len(), &k, &p), "{probe}");
    }
    assert!(tree.non_membership(&name_key_of_str("d")).is_none());
    // "e" with neighbours d and h (not adjacent) fails.
    let k = name_key_of_str("e");
    let mut p = tree.non_membership(&k).unwrap();
    p.right = tree.non_membership(&name_key_of_str("g")).unwrap().right; // h
    assert!(!verify_non_membership(&root, tree.len(), &k, &p));
    // Dropping the left end on an interior gap fails.
    let mut p = tree.non_membership(&k).unwrap();
    p.left = None;
    assert!(!verify_non_membership(&root, tree.len(), &k, &p));
}

/// Names are structured; a single component "Nat.add" is a different key from Nat.add.
#[test]
fn name_keys_are_structured() {
    let two = name_key_of_str("Nat.add");
    let mut one = vec![1u8];
    one.extend_from_slice(&(7u32).to_be_bytes());
    one.extend_from_slice(b"Nat.add");
    assert_ne!(two, one);
}

#[test]
fn public_statement_round_trips_and_rejects_trailing_bytes() {
    let s = PublicStatement {
        format_version: FORMAT_VERSION,
        checker_id: checker_id(),
        lean_export_format: LEAN_EXPORT_FORMAT.into(),
        target: "Foo.bar".into(),
        statement_digest: [1; 32],
        public_env_root: [2; 32],
        axiom_whitelist_digest: [3; 32],
        verifier_challenge: [4; 32],
    };
    let mut b = s.encode();
    assert_eq!(PublicStatement::decode(&b).unwrap(), s);
    b.push(0);
    assert!(PublicStatement::decode(&b).is_err());
}

#[test]
fn guest_input_round_trips() {
    let req = GuestRequest {
        target: "A.b".into(),
        axiom_whitelist: vec![],
        public_env_root: [9; 32],
        verifier_challenge: [8; 32],
    };
    let w = PublicWitness::default();
    let els = guest_input_elements(&[7; 32], &req, META, &w).unwrap();
    assert_eq!(els.len(), 4);
    assert_eq!(decode_request(&els[1]).unwrap(), req);
    assert_eq!(els[2], encode_export(META).unwrap());
    assert_eq!(decode_witness(&els[3]).unwrap(), w);
    assert!(guest_input_elements(&[7; 32], &req, b"{}", &w).is_err());
}

/// The witness encoding round-trips a real witness and refuses trailing, truncated and
/// out-of-range input.
/// A request followed by more bytes is refused, as a witness and a committed statement are.
#[test]
fn a_request_with_trailing_bytes_is_refused() {
    let req = GuestRequest {
        target: "A.b".into(),
        axiom_whitelist: vec![AxiomSpec {
            name: "propext".into(),
            digest: [3; 32],
        }],
        public_env_root: [9; 32],
        verifier_challenge: [8; 32],
    };
    let b = bincode::serialize(&req).unwrap();
    assert_eq!(decode_request(&b).unwrap(), req);
    for extra in [&[0u8][..], &[0; 8], b"junk"] {
        let mut longer = b.clone();
        longer.extend_from_slice(extra);
        assert!(matches!(decode_request(&longer), Err(Error::Decode(_))));
    }
    assert!(decode_request(&b[..b.len() - 1]).is_err());
}

/// The format of an export is what its first record states. A later metadata record, which
/// could state another format, is refused by both front ends.
#[test]
fn a_second_metadata_record_is_refused() {
    let meta = String::from_utf8(META.to_vec()).unwrap();
    let other = meta.replace(
        r#""format":{"version":"3.1.0"}"#,
        r#""format":{"version":"3.1.9"}"#,
    );
    assert_ne!(meta, other);
    let name = "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"x\"}}\n";
    for second in [&meta, &other] {
        for text in [
            [META, second.as_bytes()].concat(),
            [META, name.as_bytes(), second.as_bytes()].concat(),
        ] {
            assert!(parse_export(&text).is_err());
            let bin = encode_export(&text).unwrap();
            assert!(parse_export_binary(&bin).is_err());
        }
    }
    // One metadata record, first: accepted.
    let text = [META, name.as_bytes()].concat();
    parse_export(&text).unwrap();
    parse_export_binary(&encode_export(&text).unwrap()).unwrap();
}

#[test]
fn witness_encoding_round_trips() {
    use crate::merkle::{MembershipProof, NeighborProof, NonMembershipProof};
    let p = |i| MembershipProof {
        index: i,
        siblings: vec![[i as u8; 32]; 3],
    };
    let nb = |i| {
        Some(NeighborProof {
            key: vec![1, 2, i as u8],
            digest: [9; 32],
            axioms_ok: i % 2 == 0,
            proof: p(i),
        })
    };
    let w = PublicWitness {
        leaf_count: 5,
        public: vec![(vec![1, 0, 0, 0, 1, b'a'], p(0)), (vec![], p(1))],
        private: vec![
            (
                vec![3],
                NonMembershipProof {
                    left: nb(1),
                    right: nb(2),
                },
            ),
            (
                vec![4],
                NonMembershipProof {
                    left: None,
                    right: nb(3),
                },
            ),
            (
                vec![5],
                NonMembershipProof {
                    left: None,
                    right: None,
                },
            ),
        ],
    };
    let b = encode_witness(&w);
    assert_eq!(decode_witness(&b).unwrap(), w);
    assert_eq!(
        decode_witness(&encode_witness(&PublicWitness::default())).unwrap(),
        PublicWitness::default()
    );
    for cut in 0..b.len() {
        assert!(decode_witness(&b[..cut]).is_err(), "prefix {cut}");
    }
    let mut t = b.clone();
    t.push(0);
    assert!(decode_witness(&t).is_err());
    // A flag byte other than 0/1 (the first private entry's `left` flag).
    let at = b.len()
        - encode_witness(&PublicWitness {
            private: w.private.clone(),
            ..Default::default()
        })
        .len()
        + 4
        + 8
        + 4
        + 4
        + 4
        + 1;
    let mut f = b.clone();
    assert_eq!(f[at], 1);
    f[at] = 2;
    assert!(decode_witness(&f).is_err());
    if let Some(fx) = fixture("T1") {
        let w = build_witness(&fx.tree, &load("T1-solution").unwrap()).unwrap();
        assert_eq!(decode_witness(&encode_witness(&w)).unwrap(), w);
    }
}

const META: &[u8] = br#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"x","version":"4.36.0"}}}
"#;

/// The binary front end builds the same `ExportFile` as the NDJSON one, field by field, and the
/// statement digests agree, on every sample export.
#[test]
fn binary_export_parses_to_the_same_export_file() {
    let mut dirs: Vec<std::path::PathBuf> = exports_dir().into_iter().collect();
    dirs.extend(std::env::var_os("PICO_LEAN_ETHLIB_EXPORTS").map(std::path::PathBuf::from));
    let mut checked = 0;
    for d in dirs {
        let Ok(rd) = std::fs::read_dir(&d) else {
            continue;
        };
        for e in rd.flatten() {
            // The C-* corpus holds records nanoda's NDJSON parser exits the process on.
            let name = e.file_name().to_string_lossy().into_owned();
            if !name.ends_with(".ndjson") || name.starts_with("C-") {
                continue;
            }
            let text = std::fs::read(e.path()).unwrap();
            let bin = encode_export(&text).unwrap();
            if crate::canon::has_unsafe_marker(&text) {
                // nanoda would exit the process on these; the binary decoder refuses them.
                assert!(
                    matches!(parse_export_binary(&bin), Err(Error::Policy(_))),
                    "{:?}",
                    e.path()
                );
                continue;
            }
            let Ok(json) = std::panic::catch_unwind(|| parse_export(&text)) else {
                continue;
            };
            match (json, parse_export_binary(&bin)) {
                (Ok(j), Ok((b, format))) => {
                    nanoda_lib::parser::binary::same_export(&j, &b)
                        .unwrap_or_else(|m| panic!("{:?}: {m}", e.path()));
                    assert_eq!(format, export_format_version(&text).unwrap());
                }
                (Err(_), Err(_)) => {}
                (j, b) => panic!(
                    "{:?}: NDJSON {:?}, binary {:?}",
                    e.path(),
                    j.is_ok(),
                    b.is_ok()
                ),
            }
            checked += 1;
        }
    }
    eprintln!("compared on {checked} exports");
}

#[test]
fn binary_decoder_refuses_malformed_input() {
    let bin = encode_export(META).unwrap();
    assert!(parse_export_binary(&bin).is_ok());
    assert!(
        parse_export_binary(&bin[..bin.len() - 1]).is_err(),
        "truncated"
    );
    assert!(parse_export_binary(&bin[1..]).is_err(), "bad magic");
    assert!(parse_export_binary(&bin[..5]).is_err(), "no records");
    let mut trailing = bin.clone();
    trailing.push(0xff);
    assert!(parse_export_binary(&trailing).is_err(), "unknown tag");
    // A name record first: the format version must come from a leading metadata record.
    let name_first = br#"{"in":1,"str":{"pre":0,"str":"x"}}
"#;
    let b = encode_export(name_first).unwrap();
    assert!(matches!(parse_export_binary(&b), Err(Error::Parse(_))));
    // `i` must be the next index of its table; the encoder refuses to renumber.
    let skipped = [
        META,
        br#"{"in":2,"str":{"pre":0,"str":"x"}}
"#,
    ]
    .concat();
    assert!(encode_export(&skipped).is_err());
    // A non-minimal varint (a name's prefix 0 written as 0x80 0x00).
    let ok = encode_export(
        &[
            META,
            br#"{"in":1,"str":{"pre":0,"str":"x"}}
"#,
        ]
        .concat(),
    )
    .unwrap();
    assert!(parse_export_binary(&ok).is_ok());
    let at = ok.len() - 3; // tag, pre, len, 'x'
    let mut long = ok[..at].to_vec();
    long.extend_from_slice(&[0x80, 0x00]);
    long.extend_from_slice(&ok[at + 1..]);
    assert!(parse_export_binary(&long).is_err());
    // Blank lines are refused, as the NDJSON parser refuses them.
    assert!(encode_export(&[META, b"\n"].concat()).is_err());
}

/// Stack-depth probe: `PROBE_STACK=<bytes> cargo test --release stack_probe -- --ignored`.
/// A too-small stack aborts the process, so the caller bisects over separate runs.
#[test]
#[ignore]
fn stack_probe() {
    let size: usize = std::env::var("PROBE_STACK").unwrap().parse().unwrap();
    for t in ["T1", "T2"] {
        let Some(f) = fixture(t) else { return };
        let export = load(&format!("{t}-solution")).unwrap();
        let w = build_witness(&f.tree, &export).unwrap();
        let req = request(&f);
        std::thread::Builder::new()
            .stack_size(size)
            .spawn(move || check_export(&req, &export, &w).unwrap())
            .unwrap()
            .join()
            .unwrap();
    }
}

/// A bound variable index 65535 overflows nanoda's u16 loose-bvar count; with
/// overflow-checks on (workspace and guest profiles) this panics instead of wrapping to 0.
#[test]
fn bvar_index_overflow_panics() {
    let export = br#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"x","version":"4.36.0"}}}
{"in":1,"str":{"pre":0,"str":"x"}}
{"ie":0,"bvar":65535}
{"ie":1,"sort":0}
{"ie":2,"lam":{"name":1,"type":1,"body":0,"binderInfo":"default"}}
"#;
    let r = std::panic::catch_unwind(|| parse_export(export).map(|_| ()));
    assert!(r.is_err(), "expected an overflow panic, got {:?}", r);
}

/// An unsafe record is refused before parsing (nanoda itself would exit the process).
#[test]
fn unsafe_marker_is_rejected() {
    let req = GuestRequest {
        target: "A.b".into(),
        axiom_whitelist: vec![],
        public_env_root: [0; 32],
        verifier_challenge: [0; 32],
    };
    let export = br#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"x","version":"4.36.0"}}}
{"def":{"name":1,"levelParams":[],"type":0,"value":0,"hints":"opaque","safety":"unsafe"}}
"#;
    let r = check_export(&req, export, &PublicWitness::default());
    assert!(matches!(r, Err(Error::Policy(_))), "{r:?}");
    // The binary decoder refuses each unsafe flag before nanoda sees the record.
    for rec in [
        &br#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":true}}"#[..],
        br#"{"opaque":{"name":1,"levelParams":[],"type":0,"value":0,"isUnsafe":true}}"#,
        br#"{"def":{"name":1,"levelParams":[],"type":0,"value":0,"hints":"opaque","safety":"partial"}}"#,
    ] {
        let r = parse_export_binary(&encode_export(&[META, rec, b"\n"].concat()).unwrap());
        assert!(matches!(r, Err(Error::Policy(_))), "{}: {:?}", String::from_utf8_lossy(rec), r.map(|_| ()));
    }
}

/// The single-pass unsafe scan flags exactly what the three-pass one did, on every sample export
/// (T1/T2 from `PICO_LEAN_EXPORTS`, EthLib from `PICO_LEAN_ETHLIB_EXPORTS`) and on crafted lines.
#[test]
fn single_pass_unsafe_scan_matches_reference() {
    use crate::canon::{has_unsafe_marker, has_unsafe_marker_reference};
    let mut checked = 0;
    let mut dirs: Vec<std::path::PathBuf> = exports_dir().into_iter().collect();
    dirs.extend(std::env::var_os("PICO_LEAN_ETHLIB_EXPORTS").map(std::path::PathBuf::from));
    for d in dirs {
        let Ok(rd) = std::fs::read_dir(&d) else {
            continue;
        };
        for e in rd.flatten() {
            if e.path().extension().is_some_and(|x| x == "ndjson") {
                let b = std::fs::read(e.path()).unwrap();
                assert_eq!(
                    has_unsafe_marker(&b),
                    has_unsafe_marker_reference(&b),
                    "{:?}",
                    e.path()
                );
                checked += 1;
            }
        }
    }
    for s in [
        &br#"{"def":{"safety":"unsafe"}}"#[..],
        br#"{"def":{"safety":"partial"}}"#,
        br#"{"def":{"safety":"safe"}}"#,
        br#"{"axiom":{"isUnsafe":true}}"#,
        br#"{"axiom":{"isUnsafe":false}}"#,
        br#""""isUnsafe":true"#,
        br#""isUnsafe""#,
        b"",
        b"\"",
    ] {
        assert_eq!(
            has_unsafe_marker(s),
            has_unsafe_marker_reference(s),
            "{}",
            String::from_utf8_lossy(s)
        );
    }
    eprintln!("compared on {checked} exports");
}

/// An empty non-membership proof with a claimed leaf count of 0 must not pass against a
/// non-empty root; it passes only against the genuine empty root.
#[test]
fn empty_non_membership_is_bound_to_the_root() {
    use crate::merkle::NonMembershipProof;
    let mk = |s: &str| EnvLeaf {
        name: s.into(),
        key: name_key_of_str(s),
        digest: [1; 32],
        axioms_ok: true,
    };
    let tree = PublicEnvTree::new(vec![mk("a"), mk("c")]).unwrap();
    let forged = NonMembershipProof {
        left: None,
        right: None,
    };
    assert!(!verify_non_membership(
        &tree.root(),
        0,
        &name_key_of_str("b"),
        &forged
    ));
    assert!(!verify_non_membership(
        &tree.root(),
        2,
        &name_key_of_str("b"),
        &forged
    ));
    let empty = PublicEnvTree::new(vec![]).unwrap();
    assert!(verify_non_membership(
        &empty.root(),
        0,
        &name_key_of_str("b"),
        &forged
    ));
    // The same forgery through the whole check: a witness claiming an empty tree.
    let Some(f) = fixture("T1") else { return };
    let solution = load("T1-solution").unwrap();
    let ef = parse_export(&solution).unwrap();
    let a = Analysis::new(&ef).unwrap();
    let w = PublicWitness {
        leaf_count: 0,
        public: vec![],
        private: a.keys.iter().map(|k| (k.clone(), forged.clone())).collect(),
    };
    let req = request(&f);
    let r = check_export(&req, &solution, &w);
    assert!(matches!(r, Err(Error::Witness(_))), "{r:?}");
}

/// C06: `«»` components and numeric components are read the way Lean prints them.
#[test]
fn name_keys_follow_lean_escapes() {
    let s = |c: &str| {
        let mut k = vec![1u8];
        k.extend_from_slice(&(c.len() as u32).to_be_bytes());
        k.extend_from_slice(c.as_bytes());
        k
    };
    let n = |i: u64| {
        let mut k = vec![2u8];
        k.extend_from_slice(&i.to_be_bytes());
        k
    };
    let cat = |cs: &[Vec<u8>]| cs.concat();
    assert_eq!(name_key_of_str("«a.b».c"), cat(&[s("a.b"), s("c")]));
    assert_ne!(name_key_of_str("«a.b».c"), name_key_of_str("a.b.c"));
    assert_eq!(name_key_of_str("«123».foo"), cat(&[s("123"), s("foo")]));
    assert_eq!(
        name_key_of_str("_private.M.0.f"),
        cat(&[s("_private"), s("M"), n(0), s("f")])
    );
    assert_eq!(name_key_of_str("x.«0»"), cat(&[s("x"), s("0")]));
    // Not how Lean prints a number: string components.
    assert_eq!(name_key_of_str("x.007"), cat(&[s("x"), s("007")]));
    assert_eq!(
        name_key_of_str("x.99999999999999999999"),
        cat(&[s("x"), s("99999999999999999999")])
    );
    // Malformed quoting is read literally.
    assert_eq!(name_key_of_str("«a.b"), cat(&[s("«a"), s("b")]));
    assert_eq!(name_key_of_str("«a»b.c"), cat(&[s("«a»b"), s("c")]));
    assert_eq!(name_key_of_str("Nat.add"), cat(&[s("Nat"), s("add")]));
}

/// Every printed name reads back to its own key.
#[test]
fn display_names_read_back_to_their_keys() {
    for t in ["T1-solution", "T2-solution"] {
        let Some(e) = load(t) else { return };
        let ef = parse_export(&e).unwrap();
        let a = Analysis::new(&ef).unwrap();
        for (n, k) in a.names.iter().zip(&a.keys) {
            assert_eq!(&name_key_of_str(n), k, "{t}: {n}");
        }
    }
}

/// R2 N4: an absurd leaf count is refused instead of overflowing the depth computation.
#[test]
fn huge_leaf_count_is_refused() {
    use crate::merkle::{verify_membership, MembershipProof, MAX_LEAVES};
    let mk = |s: &str| EnvLeaf {
        name: s.into(),
        key: name_key_of_str(s),
        digest: [1; 32],
        axioms_ok: true,
    };
    let tree = PublicEnvTree::new(vec![mk("a"), mk("b"), mk("c")]).unwrap();
    let p = tree.membership(&name_key_of_str("b")).unwrap();
    assert!(verify_membership(
        &tree.root(),
        3,
        &name_key_of_str("b"),
        &[1; 32],
        true,
        &p
    ));
    for n in [MAX_LEAVES + 1, 1 << 63, u64::MAX] {
        let q = MembershipProof {
            index: 0,
            siblings: vec![[0; 32]; 64],
        };
        assert!(!verify_membership(
            &tree.root(),
            n,
            &name_key_of_str("b"),
            &[1; 32],
            true,
            &q
        ));
    }
}

/// R2 N5: `expected()` refuses a statement using `sorryAx` even if the whitelist admits its
/// digest under another name.
#[test]
fn expected_refuses_sorry_ax_by_key() {
    let e = br#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9","version":"4.36.0"}}}
{"in":1,"str":{"pre":0,"str":"sorryAx"}}
{"in":2,"str":{"pre":0,"str":"t"}}
{"ie":0,"sort":0}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}
{"const":{"name":1,"us":[]},"ie":1}
{"thm":{"all":[2],"levelParams":[],"name":2,"type":1,"value":1}}
"#;
    let ef = parse_export(e).unwrap();
    let a = Analysis::new(&ef).unwrap();
    let i = a.find_key(&name_key_of_str("sorryAx")).unwrap();
    let w = vec![AxiomSpec {
        name: "notSorry".into(),
        digest: a.decl_digests[i],
    }];
    let r = PublicStatement::expected(e, "t", [0; 32], &w, [0; 32]);
    assert!(
        matches!(&r, Err(Error::Policy(m)) if m.contains("sorryAx")),
        "{r:?}"
    );
}
