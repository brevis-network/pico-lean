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

/// The witness encoding round-trips a real witness and refuses trailing, truncated and
/// out-of-range input.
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

/// Deep right-nested `App` chains, nested `Let` chains, and definitional equality unfolding
/// over 12,000+ levels must verify inside a 1 MiB thread stack (8x smaller than Pico's 8 MiB
/// guest stack) without stack overflow.
#[test]
fn deep_expressions_check_on_1mib_stack() {
    use std::fmt::Write;
    let depth: usize = 12_000;
    let mut ndjson = String::with_capacity(depth * 180);
    ndjson.push_str(
        r#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9","version":"4.36.0"}}}
{"in":1,"str":{"pre":0,"str":"L"}}
{"in":2,"str":{"pre":0,"str":"nil"}}
{"in":3,"str":{"pre":0,"str":"cons"}}
{"in":4,"str":{"pre":0,"str":"idL"}}
{"in":5,"str":{"pre":0,"str":"EqL"}}
{"in":6,"str":{"pre":0,"str":"reflL"}}
{"in":7,"str":{"pre":0,"str":"x"}}
{"in":8,"str":{"pre":0,"str":"big1"}}
{"in":9,"str":{"pre":0,"str":"big2"}}
{"in":10,"str":{"pre":0,"str":"letChain"}}
{"in":11,"str":{"pre":0,"str":"target"}}
{"il":1,"succ":0}
{"ie":0,"sort":0}
{"ie":1,"sort":1}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}
{"const":{"name":1,"us":[]},"ie":2}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":2}}
{"const":{"name":2,"us":[]},"ie":3}
{"forallE":{"binderInfo":"default","body":2,"name":7,"type":2},"ie":4}
{"forallE":{"binderInfo":"default","body":4,"name":7,"type":2},"ie":5}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":3,"type":5}}
{"const":{"name":3,"us":[]},"ie":6}
{"ie":7,"bvar":0}
{"ie":8,"lam":{"binderInfo":"default","body":7,"name":7,"type":2}}
{"def":{"all":[4],"hints":{"regular":1},"levelParams":[],"name":4,"safety":"safe","type":4,"value":8}}
{"const":{"name":4,"us":[]},"ie":9}
{"forallE":{"binderInfo":"default","body":0,"name":7,"type":2},"ie":10}
{"forallE":{"binderInfo":"default","body":10,"name":7,"type":2},"ie":11}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":5,"type":11}}
{"const":{"name":5,"us":[]},"ie":12}
{"app":{"arg":7,"fn":12},"ie":13}
{"app":{"arg":7,"fn":13},"ie":14}
{"forallE":{"binderInfo":"default","body":14,"name":7,"type":2},"ie":15}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":6,"type":15}}
{"const":{"name":6,"us":[]},"ie":16}
{"app":{"arg":3,"fn":6},"ie":17}
{"app":{"arg":3,"fn":9},"ie":18}
{"app":{"arg":18,"fn":6},"ie":19}
"#,
    );
    let mut next_ie: usize = 20;
    // Build `big1`: right-nested `cons nil (cons nil (... nil))` of depth `depth`.
    let mut cur1: usize = 3; // nil
    for _ in 0..depth {
        let e = next_ie;
        next_ie += 1;
        writeln!(ndjson, r#"{{"app":{{"arg":{cur1},"fn":17}},"ie":{e}}}"#).unwrap();
        cur1 = e;
    }
    writeln!(
        ndjson,
        r#"{{"def":{{"all":[8],"hints":{{"regular":2}},"levelParams":[],"name":8,"safety":"safe","type":2,"value":{cur1}}}}}"#
    )
    .unwrap();

    // Build `big2`: right-nested `cons (idL nil) (cons (idL nil) (... nil))` of depth `depth`,
    // forcing `infer_app` + `def_eq` + delta/beta reduction across the entire 12,000-deep spine!
    let mut cur2: usize = 3; // nil
    for _ in 0..depth {
        let e = next_ie;
        next_ie += 1;
        writeln!(ndjson, r#"{{"app":{{"arg":{cur2},"fn":19}},"ie":{e}}}"#).unwrap();
        cur2 = e;
    }
    writeln!(
        ndjson,
        r#"{{"def":{{"all":[9],"hints":{{"regular":2}},"levelParams":[],"name":9,"safety":"safe","type":2,"value":{cur2}}}}}"#
    )
    .unwrap();

    // Build a 4,000-deep `Let` chain returning `big2`.
    let big2_const = next_ie;
    next_ie += 1;
    writeln!(ndjson, r#"{{"const":{{"name":9,"us":[]}},"ie":{big2_const}}}"#).unwrap();
    let mut let_cur = 7usize; // bvar 0
    for i in 0..4_000usize {
        let val_ie = if i == 3_999 { big2_const } else { 7 };
        let e = next_ie;
        next_ie += 1;
        writeln!(
            ndjson,
            r#"{{"ie":{e},"letE":{{"body":{let_cur},"name":7,"nondep":false,"type":2,"value":{val_ie}}}}}"#
        )
        .unwrap();
        let_cur = e;
    }
    writeln!(
        ndjson,
        r#"{{"def":{{"all":[10],"hints":{{"regular":3}},"levelParams":[],"name":10,"safety":"safe","type":2,"value":{let_cur}}}}}"#
    )
    .unwrap();

    // Target theorem: `EqL big1 letChain := reflL big2`
    let big1_const = next_ie;
    next_ie += 1;
    let let_const = next_ie;
    next_ie += 1;
    let eq1 = next_ie;
    next_ie += 1;
    let thm_ty = next_ie;
    next_ie += 1;
    let thm_val = next_ie;
    writeln!(ndjson, r#"{{"const":{{"name":8,"us":[]}},"ie":{big1_const}}}"#).unwrap();
    writeln!(ndjson, r#"{{"const":{{"name":10,"us":[]}},"ie":{let_const}}}"#).unwrap();
    writeln!(ndjson, r#"{{"app":{{"arg":{big1_const},"fn":12}},"ie":{eq1}}}"#).unwrap();
    writeln!(ndjson, r#"{{"app":{{"arg":{let_const},"fn":{eq1}}},"ie":{thm_ty}}}"#).unwrap();
    writeln!(ndjson, r#"{{"app":{{"arg":{big2_const},"fn":16}},"ie":{thm_val}}}"#).unwrap();
    writeln!(
        ndjson,
        r#"{{"thm":{{"all":[11],"levelParams":[],"name":11,"type":{thm_ty},"value":{thm_val}}}}}"#
    )
    .unwrap();

    let export_bytes = ndjson.into_bytes();
    let export_bin = encode_export(&export_bytes).unwrap();
    let ef = parse_export(&export_bytes).unwrap();
    let analysis = Analysis::new(&ef).unwrap();
    let axiom_names = ["L", "nil", "cons", "EqL", "reflL"];
    let whitelist = crate::canon::whitelist_of(&analysis, &axiom_names).unwrap();
    let leaves: Vec<EnvLeaf> = axiom_names
        .iter()
        .map(|&s| {
            let k = name_key_of_str(s);
            let idx = analysis.find_key(&k).unwrap();
            EnvLeaf {
                name: s.into(),
                key: k,
                digest: analysis.unit_digest(idx),
                axioms_ok: true,
            }
        })
        .collect();
    let pub_tree = PublicEnvTree::new(leaves).unwrap();
    let witness = build_witness(&pub_tree, &export_bytes).unwrap();
    let witness_bin = crate::encode_witness(&witness);
    let req = GuestRequest {
        target: "target".into(),
        axiom_whitelist: whitelist,
        public_env_root: pub_tree.root(),
        verifier_challenge: [0x42; 32],
    };

    // Execute full guest streaming check (`parse_export_binary` -> drop -> `check_parsed_export_raw_witness`)
    // on a 1 MiB stack!
    let stmt = std::thread::Builder::new()
        .name("guest_1mib_stack".into())
        .stack_size(1 << 20)
        .spawn(move || {
            let (ef, fmt) = parse_export_binary(&export_bin).unwrap();
            drop(export_bin);
            crate::check_parsed_export_raw_witness(&req, ef, &fmt, witness_bin).unwrap()
        })
        .unwrap()
        .join()
        .unwrap();
    assert_eq!(stmt.verifier_challenge, [0x42; 32]);
}

/// Zero-copy raw-witness verification must match `decode_witness` + `check_export_binary` on valid
/// witnesses, malformed wire encodings, and every witness-tampering case.
#[test]
fn streaming_raw_witness_matches_decoded_witness_checks() {
    let e = br#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9","version":"4.36.0"}}}
{"in":1,"str":{"pre":0,"str":"P"}}
{"in":2,"str":{"pre":0,"str":"p"}}
{"in":3,"str":{"pre":0,"str":"priv_helper"}}
{"in":4,"str":{"pre":0,"str":"t"}}
{"ie":0,"sort":0}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}
{"const":{"name":1,"us":[]},"ie":1}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":1}}
{"const":{"name":2,"us":[]},"ie":2}
{"def":{"all":[3],"hints":{"regular":1},"levelParams":[],"name":3,"safety":"safe","type":1,"value":2}}
{"const":{"name":3,"us":[]},"ie":3}
{"thm":{"all":[4],"levelParams":[],"name":4,"type":1,"value":3}}
"#;
    let export_bin = encode_export(e).unwrap();
    let ef = parse_export(e).unwrap();
    let a = Analysis::new(&ef).unwrap();
    let whitelist = crate::canon::whitelist_of(&a, &["P", "p"]).unwrap();
    let leaves: Vec<EnvLeaf> = ["P", "p"]
        .iter()
        .map(|&s| {
            let k = name_key_of_str(s);
            let idx = a.find_key(&k).unwrap();
            EnvLeaf {
                name: s.into(),
                key: k,
                digest: a.unit_digest(idx),
                axioms_ok: true,
            }
        })
        .collect();
    let tree = PublicEnvTree::new(leaves).unwrap();
    let valid_w = build_witness(&tree, e).unwrap();
    let valid_raw = crate::encode_witness(&valid_w);
    let req = GuestRequest {
        target: "t".into(),
        axiom_whitelist: whitelist,
        public_env_root: tree.root(),
        verifier_challenge: [0x99; 32],
    };

    // Valid run commits identical PublicStatement bytes.
    let s1 = check_export_binary(&req, &export_bin, &valid_w).unwrap();
    let s2 = crate::check_export_binary_raw_witness(&req, &export_bin, valid_raw.clone()).unwrap();
    assert_eq!(s1.encode(), s2.encode());

    // Wire-format decode rejections.
    let mut bad_magic = valid_raw.clone();
    bad_magic[0] = b'X';
    assert!(matches!(
        crate::check_export_binary_raw_witness(&req, &export_bin, bad_magic),
        Err(Error::Decode(_))
    ));
    assert!(matches!(
        crate::check_export_binary_raw_witness(
            &req,
            &export_bin,
            valid_raw[..valid_raw.len() - 1].to_vec()
        ),
        Err(Error::Decode(_))
    ));
    let mut trailing = valid_raw.clone();
    trailing.push(0);
    assert!(matches!(
        crate::check_export_binary_raw_witness(&req, &export_bin, trailing),
        Err(Error::Decode(_))
    ));

    // Semantic witness tampering parity with `check_export_binary`.
    let mut cases: Vec<PublicWitness> = Vec::new();
    // 1. Duplicate public entry
    let mut w = valid_w.clone();
    w.public.push(w.public[0].clone());
    cases.push(w);
    // 2. Duplicate private entry
    let mut w = valid_w.clone();
    w.private.push(w.private[0].clone());
    cases.push(w);
    // 3. Missing private entry
    let mut w = valid_w.clone();
    w.private.pop();
    cases.push(w);
    // 4. Unused extra public entry
    let mut w = valid_w.clone();
    w.public
        .push((name_key_of_str("nonexistent"), w.public[0].1.clone()));
    cases.push(w);
    // 5. Unused extra private entry (declaration present in both public and private)
    let mut w = valid_w.clone();
    w.private
        .push((w.public[0].0.clone(), w.private[0].1.clone()));
    cases.push(w);
    // 6. Tampered membership sibling
    let mut w = valid_w.clone();
    w.public[0].1.siblings[0][0] ^= 1;
    cases.push(w);

    for bad_w in cases {
        let expected_err = check_export_binary(&req, &export_bin, &bad_w).unwrap_err();
        let got_err = crate::check_export_binary_raw_witness(
            &req,
            &export_bin,
            crate::encode_witness(&bad_w),
        )
        .unwrap_err();
        assert_eq!(got_err, expected_err);
    }
}

#[test]
fn segmented_private_env_chaining_end_to_end_and_security() {
    // Public: P : Prop, Q : Prop, p : P, p_to_q : P -> Q
    // Seg 0 private: helper0 : P := p; lem0 : P := helper0
    // Seg 1 private: priv_id : Q -> Q := fun x => x; lem1 : Q := p_to_q lem0
    // Seg 2 private (final): target : Q := priv_id lem1
    let e = br#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9","version":"4.36.0"}}}
{"in":1,"str":{"pre":0,"str":"P"}}
{"in":2,"str":{"pre":0,"str":"Q"}}
{"in":3,"str":{"pre":0,"str":"p"}}
{"in":4,"str":{"pre":0,"str":"p_to_q"}}
{"in":5,"str":{"pre":0,"str":"x"}}
{"in":6,"str":{"pre":0,"str":"helper0"}}
{"in":7,"str":{"pre":0,"str":"lem0"}}
{"in":8,"str":{"pre":0,"str":"priv_id"}}
{"in":9,"str":{"pre":0,"str":"lem1"}}
{"in":10,"str":{"pre":0,"str":"target"}}
{"ie":0,"sort":0}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":0}}
{"const":{"name":1,"us":[]},"ie":1}
{"const":{"name":2,"us":[]},"ie":2}
{"forallE":{"binderInfo":"default","body":2,"name":5,"type":1},"ie":3}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":3,"type":1}}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":4,"type":3}}
{"const":{"name":3,"us":[]},"ie":4}
{"const":{"name":4,"us":[]},"ie":5}
{"def":{"all":[6],"hints":{"regular":1},"levelParams":[],"name":6,"safety":"safe","type":1,"value":4}}
{"const":{"name":6,"us":[]},"ie":6}
{"thm":{"all":[7],"levelParams":[],"name":7,"type":1,"value":6}}
{"const":{"name":7,"us":[]},"ie":7}
{"forallE":{"binderInfo":"default","body":2,"name":5,"type":2},"ie":8}
{"bvar":0,"ie":9}
{"ie":10,"lam":{"binderInfo":"default","body":9,"name":5,"type":2}}
{"def":{"all":[8],"hints":{"regular":1},"levelParams":[],"name":8,"safety":"safe","type":8,"value":10}}
{"const":{"name":8,"us":[]},"ie":11}
{"app":{"arg":7,"fn":5},"ie":12}
{"thm":{"all":[9],"levelParams":[],"name":9,"type":2,"value":12}}
{"const":{"name":9,"us":[]},"ie":13}
{"app":{"arg":13,"fn":11},"ie":14}
{"thm":{"all":[10],"levelParams":[],"name":10,"type":2,"value":14}}
"#;

    let ef = parse_export(e).unwrap();
    let a = Analysis::new(&ef).unwrap();
    let pub_names = ["P", "Q", "p", "p_to_q"];
    let whitelist = crate::canon::whitelist_of(&a, &pub_names).unwrap();
    let leaves: Vec<EnvLeaf> = pub_names
        .iter()
        .map(|&s| {
            let k = name_key_of_str(s);
            let idx = a.find_key(&k).unwrap();
            EnvLeaf {
                name: s.into(),
                key: k,
                digest: a.unit_digest(idx),
                axioms_ok: true,
            }
        })
        .collect();
    let tree = PublicEnvTree::new(leaves).unwrap();
    let pruned = crate::pubenv::prune_for_guest(e, &tree).unwrap();
    let base_req = GuestRequest {
        target: "target".into(),
        axiom_whitelist: whitelist,
        public_env_root: tree.root(),
        verifier_challenge: [0xAB; 32],
    };

    // Baseline single-segment execution for exact statement comparison.
    let single_stmt = check_export(&base_req, &pruned.export, &pruned.witness).unwrap();

    // Slice the 5 private units (`helper0`, `lem0`, `priv_id`, `lem1`, `target`) into 3 segments:
    // [0..2) -> [2..4) -> [4..5).
    let salt = [0x77u8; 32];
    let segs = crate::pubenv::slice_pruned_export_by_ranges(
        &pruned.export,
        &tree,
        &[(0, 2), (2, 4), (4, 5)],
        salt,
        &base_req,
    )
    .unwrap();
    assert_eq!(segs.len(), 3);
    assert_eq!(segs[0].request.priv_root_in, crate::EMPTY_PRIV_ROOT);
    assert_eq!(segs[0].request.priv_root_out, segs[1].request.priv_root_in);
    assert_eq!(segs[1].request.priv_root_out, segs[2].request.priv_root_in);

    // Proof-only private `helper0` (used solely inside `lem0`'s proof) must be pruned away from
    // segments 1 and 2, because `lem0` enters segments 1+ as a verified prior-private theorem!
    let helper0_key = name_key_of_str("helper0");
    for s in &segs[1..] {
        assert!(!s.witness.prior_private.iter().any(|(k, _)| k == &helper0_key));
        assert!(!s.witness.new_private.iter().any(|(k, _, _)| k == &helper0_key));
    }

    // Run every segment through the exact guest request/witness decode & check path.
    let mut committed = Vec::new();
    for (idx, seg) in segs.iter().enumerate() {
        let decoded_req = crate::decode_any_request(&seg.request_bytes).unwrap();
        assert_eq!(decoded_req, crate::AnyRequest::Segment(seg.request.clone()));

        let mut trailing_req = seg.request_bytes.clone();
        trailing_req.push(0);
        assert!(crate::decode_any_request(&trailing_req).is_err());

        let decoded_wit = crate::decode_segment_witness(&seg.witness_bytes).unwrap();
        assert_eq!(decoded_wit, seg.witness);

        let (seg_ef, fmt) = parse_export_binary(&seg.export_bin).unwrap();
        let out = crate::check_any_parsed_export_raw_witness(
            &decoded_req,
            seg_ef,
            &fmt,
            seg.witness_bytes.clone(),
        )
        .unwrap();
        assert_eq!(
            out.encode(),
            seg.expected_statement.encode(),
            "segment {idx}"
        );
        let roundtrip = crate::SegmentStatement::decode(&out.encode()).unwrap();
        assert_eq!(roundtrip, seg.expected_statement);
        committed.push(roundtrip);
    }

    assert!(!committed[0].is_final && committed[0].target.is_empty());
    assert!(!committed[1].is_final && committed[1].target.is_empty());
    assert!(committed[2].is_final);
    assert_eq!(committed[2].target, single_stmt.target);
    assert_eq!(committed[2].statement_digest, single_stmt.statement_digest);
    assert_eq!(committed[2].public_env_root, single_stmt.public_env_root);

    // Negative cases:
    // 1. Wrong chain_salt in segment 1 must fail witness verification against `priv_root_in`.
    let mut bad_salt_req = segs[1].request.clone();
    bad_salt_req.chain_salt[0] ^= 1;
    assert!(matches!(
        crate::check_segment_export_binary(
            &bad_salt_req,
            &segs[1].export_bin,
            segs[1].witness_bytes.clone()
        ),
        Err(Error::Witness(_))
    ));

    // 2. Wrong priv_root_out must fail.
    let mut bad_out_req = segs[0].request.clone();
    bad_out_req.priv_root_out[0] ^= 1;
    assert!(matches!(
        crate::check_segment_export_binary(
            &bad_out_req,
            &segs[0].export_bin,
            segs[0].witness_bytes.clone()
        ),
        Err(Error::Witness(_))
    ));

    // 3. Replaying segment 0's `NewPrivate` insertions on top of `priv_root_1` (duplicate private
    //    declaration shadowing attack) must be rejected!
    let mut replay_req = segs[0].request.clone();
    replay_req.priv_root_in = segs[0].request.priv_root_out;
    assert!(matches!(
        crate::check_segment_export_binary(
            &replay_req,
            &segs[0].export_bin,
            segs[0].witness_bytes.clone()
        ),
        Err(Error::Witness(_))
    ));

    // 4. Non-final segment carrying a non-empty target must be rejected.
    let mut bad_target_req = segs[0].request.clone();
    bad_target_req.target = "target".into();
    assert!(matches!(
        crate::check_segment_export_binary(
            &bad_target_req,
            &segs[0].export_bin,
            segs[0].witness_bytes.clone()
        ),
        Err(Error::Policy(_))
    ));
}

#[test]
fn segmented_private_inductive_after_private_def() {
    // Regression test for mixed singleton + multi-declaration inductive units across segments:
    // - Public: `True` inductive block (`True`, `True.intro`, `True.rec`)
    // - Segment 0 private: `def PrivProp : Prop := True`
    // - Segment 1 private: `inductive Wrap : Type | mk : PrivProp -> Wrap` (declared AFTER
    //   `PrivProp` and depending directly on `PrivProp`)
    // - Segment 2 private (final): `theorem target : True := Wrap.rec (fun _ => True) id (Wrap.mk True.intro)`
    let e = br#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9","version":"4.36.0"}}}
{"in":1,"str":{"pre":0,"str":"True"}}
{"in":2,"str":{"pre":1,"str":"intro"}}
{"in":3,"str":{"pre":1,"str":"rec"}}
{"in":4,"str":{"pre":0,"str":"u"}}
{"in":5,"str":{"pre":0,"str":"motive"}}
{"in":6,"str":{"pre":0,"str":"t"}}
{"in":7,"str":{"pre":0,"str":"intro"}}
{"in":8,"str":{"pre":0,"str":"PrivProp"}}
{"in":9,"str":{"pre":0,"str":"Wrap"}}
{"in":10,"str":{"pre":9,"str":"mk"}}
{"in":11,"str":{"pre":9,"str":"rec"}}
{"in":12,"str":{"pre":0,"str":"mk"}}
{"in":13,"str":{"pre":0,"str":"h"}}
{"in":14,"str":{"pre":0,"str":"target"}}
{"il":1,"param":4}
{"il":2,"succ":0}
{"ie":0,"sort":0}
{"ie":1,"sort":1}
{"const":{"name":1,"us":[]},"ie":2}
{"const":{"name":2,"us":[]},"ie":3}
{"bvar":0,"ie":4}
{"bvar":2,"ie":5}
{"forallE":{"binderInfo":"default","body":1,"name":6,"type":2},"ie":6}
{"app":{"arg":3,"fn":4},"ie":7}
{"app":{"arg":4,"fn":5},"ie":8}
{"forallE":{"binderInfo":"default","body":8,"name":6,"type":2},"ie":9}
{"forallE":{"binderInfo":"default","body":9,"name":7,"type":7},"ie":10}
{"forallE":{"binderInfo":"implicit","body":10,"name":5,"type":6},"ie":11}
{"ie":12,"lam":{"binderInfo":"default","body":4,"name":7,"type":7}}
{"ie":13,"lam":{"binderInfo":"default","body":12,"name":5,"type":6}}
{"inductive":{"ctors":[{"cidx":0,"induct":1,"isUnsafe":false,"levelParams":[],"name":2,"numFields":0,"numParams":0,"type":2}],"recs":[{"all":[1],"isUnsafe":false,"k":true,"levelParams":[4],"name":3,"numIndices":0,"numMinors":1,"numMotives":1,"numParams":0,"rules":[{"ctor":2,"nfields":0,"rhs":13}],"type":11}],"types":[{"all":[1],"ctors":[2],"isRec":false,"isReflexive":false,"isUnsafe":false,"levelParams":[],"name":1,"numIndices":0,"numNested":0,"numParams":0,"type":0}]}}
{"def":{"all":[8],"hints":{"regular":1},"levelParams":[],"name":8,"safety":"safe","type":0,"value":2}}
{"ie":14,"sort":2}
{"const":{"name":8,"us":[]},"ie":15}
{"const":{"name":9,"us":[]},"ie":16}
{"forallE":{"binderInfo":"default","body":16,"name":13,"type":15},"ie":17}
{"forallE":{"binderInfo":"default","body":1,"name":6,"type":16},"ie":18}
{"const":{"name":10,"us":[]},"ie":19}
{"bvar":1,"ie":20}
{"app":{"arg":4,"fn":19},"ie":21}
{"app":{"arg":21,"fn":20},"ie":22}
{"forallE":{"binderInfo":"default","body":22,"name":13,"type":15},"ie":23}
{"forallE":{"binderInfo":"default","body":8,"name":6,"type":16},"ie":24}
{"forallE":{"binderInfo":"default","body":24,"name":12,"type":23},"ie":25}
{"forallE":{"binderInfo":"implicit","body":25,"name":5,"type":18},"ie":26}
{"app":{"arg":4,"fn":20},"ie":27}
{"ie":28,"lam":{"binderInfo":"default","body":27,"name":13,"type":15}}
{"ie":29,"lam":{"binderInfo":"default","body":28,"name":12,"type":23}}
{"ie":30,"lam":{"binderInfo":"default","body":29,"name":5,"type":18}}
{"inductive":{"ctors":[{"cidx":0,"induct":9,"isUnsafe":false,"levelParams":[],"name":10,"numFields":1,"numParams":0,"type":17}],"recs":[{"all":[9],"isUnsafe":false,"k":false,"levelParams":[4],"name":11,"numIndices":0,"numMinors":1,"numMotives":1,"numParams":0,"rules":[{"ctor":10,"nfields":1,"rhs":30}],"type":26}],"types":[{"all":[9],"ctors":[10],"isRec":false,"isReflexive":false,"isUnsafe":false,"levelParams":[],"name":9,"numIndices":0,"numNested":0,"numParams":0,"type":14}]}}
{"const":{"name":11,"us":[0]},"ie":31}
{"ie":32,"lam":{"binderInfo":"default","body":2,"name":6,"type":16}}
{"ie":33,"lam":{"binderInfo":"default","body":4,"name":13,"type":15}}
{"app":{"arg":3,"fn":19},"ie":34}
{"app":{"arg":32,"fn":31},"ie":35}
{"app":{"arg":33,"fn":35},"ie":36}
{"app":{"arg":34,"fn":36},"ie":37}
{"thm":{"all":[14],"levelParams":[],"name":14,"type":2,"value":37}}
"#;

    let ef = parse_export(e).unwrap();
    let a = Analysis::new(&ef).unwrap();
    // Verify units follow strict export declaration order `0..n`:
    // unit 0 = True [0..3), unit 1 = PrivProp [3..4), unit 2 = Wrap [4..7), unit 3 = target [7..8).
    assert_eq!(a.units.len(), 4);
    assert_eq!(
        a.units
            .iter()
            .map(|&(s, e, _)| (s, e))
            .collect::<Vec<_>>(),
        vec![(0, 3), (3, 4), (4, 7), (7, 8)]
    );

    let true_digest = a.units[0].2;
    let leaves: Vec<EnvLeaf> = ["True", "True.intro", "True.rec"]
        .iter()
        .map(|&s| EnvLeaf {
            name: s.into(),
            key: name_key_of_str(s),
            digest: true_digest,
            axioms_ok: true,
        })
        .collect();
    let tree = PublicEnvTree::new(leaves).unwrap();
    let pruned = crate::pubenv::prune_for_guest(e, &tree).unwrap();
    let base_req = GuestRequest {
        target: "target".into(),
        axiom_whitelist: vec![],
        public_env_root: tree.root(),
        verifier_challenge: [0x5A; 32],
    };

    // Baseline single-segment execution + profiled per-unit costs.
    let single_bin = encode_export(&pruned.export).unwrap();
    let single_wit = crate::encode_witness(&pruned.witness);
    let (single_ef, single_fmt) = parse_export_binary(&single_bin).unwrap();
    let (single_out, unit_costs) = crate::check_any_parsed_export_raw_witness_profiled(
        &crate::AnyRequest::Single(base_req.clone()),
        single_ef,
        &single_fmt,
        single_wit,
        Some(&|| 100),
    )
    .unwrap();
    assert_eq!(unit_costs.len(), 3);

    // Slice into 3 segments ([0..1) = PrivProp, [1..2) = Wrap block, [2..3) = target).
    let salt = [0x33u8; 32];
    let segs = crate::pubenv::slice_pruned_export_by_ranges(
        &pruned.export,
        &tree,
        &[(0, 1), (1, 2), (2, 3)],
        salt,
        &base_req,
    )
    .unwrap();
    assert_eq!(segs.len(), 3);
    assert_eq!(segs[1].witness.new_private.len(), 3); // Wrap, Wrap.mk, Wrap.rec
    assert_eq!(segs[2].witness.prior_private.len(), 4); // PrivProp + Wrap, Wrap.mk, Wrap.rec

    let mut committed = Vec::new();
    for (idx, seg) in segs.iter().enumerate() {
        let req = crate::decode_any_request(&seg.request_bytes).unwrap();
        let (seg_ef, fmt) = parse_export_binary(&seg.export_bin).unwrap();
        let out = crate::check_any_parsed_export_raw_witness(
            &req,
            seg_ef,
            &fmt,
            seg.witness_bytes.clone(),
        )
        .unwrap();
        assert_eq!(out.encode(), seg.expected_statement.encode(), "seg {idx}");
        committed.push(crate::SegmentStatement::decode(&out.encode()).unwrap());
    }
    let single_stmt = match single_out {
        crate::CheckedOutput::Single(s) => s,
        _ => panic!("expected single statement"),
    };
    assert!(committed[2].is_final);
    assert_eq!(committed[2].statement_digest, single_stmt.statement_digest);
}

#[test]
fn a_theorem_whose_proof_a_later_unit_unfolds_is_found() {
    // Public: T : Prop, tt : T, D : Type, d0 : D, EqD : D -> D -> Prop, reflD : EqD t t
    // Private units, in order:
    //   0  inductive W : Prop | mk : T -> W   (eliminates into Type: one constructor, a proof field)
    //   1  theorem pad1 : T := tt
    //   2  theorem thm_w : W := W.mk tt
    //   3  theorem pad2 : T := tt
    //   4  theorem target : EqD (W.rec (fun _ => D) (fun _ => d0) thm_w) d0 := reflD d0
    // `W.rec` reduces only once `thm_w` is unfolded to `W.mk`, so `target` needs that proof.
    let e = br#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9","version":"4.36.0"}}}
{"in":1,"str":{"pre":0,"str":"T"}}
{"in":2,"str":{"pre":0,"str":"tt"}}
{"in":3,"str":{"pre":0,"str":"W"}}
{"in":4,"str":{"pre":3,"str":"mk"}}
{"in":5,"str":{"pre":3,"str":"rec"}}
{"in":6,"str":{"pre":0,"str":"u"}}
{"in":7,"str":{"pre":0,"str":"motive"}}
{"in":8,"str":{"pre":0,"str":"h"}}
{"in":9,"str":{"pre":0,"str":"t"}}
{"in":10,"str":{"pre":0,"str":"D"}}
{"in":11,"str":{"pre":0,"str":"d0"}}
{"in":12,"str":{"pre":0,"str":"EqD"}}
{"in":13,"str":{"pre":0,"str":"reflD"}}
{"in":14,"str":{"pre":0,"str":"thm_w"}}
{"in":15,"str":{"pre":0,"str":"target"}}
{"in":16,"str":{"pre":0,"str":"pad1"}}
{"in":17,"str":{"pre":0,"str":"pad2"}}
{"il":1,"param":6}
{"il":2,"succ":0}
{"ie":0,"sort":0}
{"ie":1,"sort":1}
{"ie":2,"sort":2}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}
{"const":{"name":1,"us":[]},"ie":3}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":3}}
{"const":{"name":2,"us":[]},"ie":4}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":10,"type":2}}
{"const":{"name":10,"us":[]},"ie":5}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":11,"type":5}}
{"const":{"name":11,"us":[]},"ie":6}
{"forallE":{"binderInfo":"default","body":0,"name":9,"type":5},"ie":7}
{"forallE":{"binderInfo":"default","body":7,"name":9,"type":5},"ie":8}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":12,"type":8}}
{"const":{"name":12,"us":[]},"ie":9}
{"bvar":0,"ie":10}
{"app":{"arg":10,"fn":9},"ie":11}
{"app":{"arg":10,"fn":11},"ie":12}
{"forallE":{"binderInfo":"default","body":12,"name":9,"type":5},"ie":13}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":13,"type":13}}
{"const":{"name":13,"us":[]},"ie":14}
{"const":{"name":3,"us":[]},"ie":15}
{"forallE":{"binderInfo":"default","body":15,"name":8,"type":3},"ie":16}
{"forallE":{"binderInfo":"default","body":1,"name":9,"type":15},"ie":17}
{"const":{"name":4,"us":[]},"ie":18}
{"bvar":1,"ie":19}
{"app":{"arg":10,"fn":18},"ie":20}
{"app":{"arg":20,"fn":19},"ie":21}
{"forallE":{"binderInfo":"default","body":21,"name":8,"type":3},"ie":22}
{"bvar":2,"ie":23}
{"app":{"arg":10,"fn":23},"ie":24}
{"forallE":{"binderInfo":"default","body":24,"name":9,"type":15},"ie":25}
{"forallE":{"binderInfo":"default","body":25,"name":4,"type":22},"ie":26}
{"forallE":{"binderInfo":"implicit","body":26,"name":7,"type":17},"ie":27}
{"app":{"arg":10,"fn":19},"ie":28}
{"ie":29,"lam":{"binderInfo":"default","body":28,"name":8,"type":3}}
{"ie":30,"lam":{"binderInfo":"default","body":29,"name":4,"type":22}}
{"ie":31,"lam":{"binderInfo":"default","body":30,"name":7,"type":17}}
{"inductive":{"ctors":[{"cidx":0,"induct":3,"isUnsafe":false,"levelParams":[],"name":4,"numFields":1,"numParams":0,"type":16}],"recs":[{"all":[3],"isUnsafe":false,"k":false,"levelParams":[6],"name":5,"numIndices":0,"numMinors":1,"numMotives":1,"numParams":0,"rules":[{"ctor":4,"nfields":1,"rhs":31}],"type":27}],"types":[{"all":[3],"ctors":[4],"isRec":false,"isReflexive":false,"isUnsafe":false,"levelParams":[],"name":3,"numIndices":0,"numNested":0,"numParams":0,"type":0}]}}
{"thm":{"all":[16],"levelParams":[],"name":16,"type":3,"value":4}}
{"app":{"arg":4,"fn":18},"ie":32}
{"thm":{"all":[14],"levelParams":[],"name":14,"type":15,"value":32}}
{"thm":{"all":[17],"levelParams":[],"name":17,"type":3,"value":4}}
{"const":{"name":14,"us":[]},"ie":33}
{"const":{"name":5,"us":[2]},"ie":34}
{"ie":35,"lam":{"binderInfo":"default","body":5,"name":9,"type":15}}
{"app":{"arg":35,"fn":34},"ie":36}
{"ie":37,"lam":{"binderInfo":"default","body":6,"name":8,"type":3}}
{"app":{"arg":37,"fn":36},"ie":38}
{"app":{"arg":33,"fn":38},"ie":39}
{"app":{"arg":39,"fn":9},"ie":40}
{"app":{"arg":6,"fn":40},"ie":41}
{"app":{"arg":6,"fn":14},"ie":42}
{"thm":{"all":[15],"levelParams":[],"name":15,"type":41,"value":42}}
"#;

    let ef = parse_export(e).unwrap();
    let a = Analysis::new(&ef).unwrap();
    let pub_names = ["T", "tt", "D", "d0", "EqD", "reflD"];
    let leaves: Vec<EnvLeaf> = pub_names
        .iter()
        .map(|&s| {
            let key = name_key_of_str(s);
            let digest = a.unit_digest(a.find_key(&key).unwrap());
            EnvLeaf {
                name: s.into(),
                key,
                digest,
                axioms_ok: true,
            }
        })
        .collect();
    let tree = PublicEnvTree::new(leaves).unwrap();
    let pruned = crate::pubenv::prune_for_guest(e, &tree).unwrap();
    let req = GuestRequest {
        target: "target".into(),
        axiom_whitelist: crate::canon::whitelist_of(&a, &pub_names).unwrap(),
        public_env_root: tree.root(),
        verifier_challenge: [0x5A; 32],
    };
    check_export(&req, &pruned.export, &pruned.witness).unwrap();

    // Whether each segment of a cut passes; nanoda's refusals are panics.
    let passes = |ranges: &[(usize, usize)]| -> Vec<bool> {
        crate::pubenv::slice_pruned_export_by_ranges(&pruned.export, &tree, ranges, [7; 32], &req)
            .unwrap()
            .into_iter()
            .map(|s| {
                std::panic::catch_unwind(|| {
                    crate::check_segment_export_binary(&s.request, &s.export_bin, s.witness_bytes)
                })
                .is_ok_and(|r| r.unwrap() == s.expected_statement)
            })
            .collect()
    };
    assert_eq!(passes(&[(0, 3), (3, 5)]), [true, false]);

    let find = |units| {
        let mut found = Vec::new();
        crate::find_unfolded_private_theorems(
            &req,
            &encode_export(&pruned.export).unwrap(),
            &crate::encode_witness(&pruned.witness),
            units,
            || (),
            |unit, first| found.push((unit, first)),
        )
        .unwrap();
        found
    };
    // The segment with `target` (4) may start at `thm_w` (2), and no later.
    assert_eq!(find(3..5), [(4, 2)]);
    assert_eq!(find(4..5), [(4, 2)]);
    assert_eq!(find(2..5), []);
    assert_eq!(find(1..2), []);
    assert_eq!(passes(&[(0, 2), (2, 5)]), [true, true]);
    assert_eq!(passes(&[(0, 1), (1, 2), (2, 5)]), [true, true, true]);
}
