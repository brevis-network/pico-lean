//! Native tests on the T1/T2 exports. The tests that need them are ignored by default: set
//! `PICO_LEAN_EXPORTS` to the directory holding `T1-solution.ndjson` etc.
//! (`tests/scripts/gen_exports.sh` writes them) and run the tests with `-- --include-ignored`.
//! Run without the directory, they fail.

use super::*;
use crate::{
    canon::{encode_export, name_key_of_str, parse_export, parse_export_binary, Analysis, Kind},
    merkle::{verify_non_membership, EnvLeaf, PublicEnvTree},
};

/// What a test that needs the exports says when it is run without them.
const NEEDS_EXPORTS: &str =
    "set PICO_LEAN_EXPORTS to the directory tests/scripts/gen_exports.sh wrote";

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
    }
}

fn run(f: &Fixture, export: Vec<u8>) -> Result<PublicStatement, Error> {
    let w = build_witness(&f.tree, &export)?;
    let req = request(f);
    big_stack(move || check_export(&req, &export, &w))
}

#[test]
#[ignore = "needs PICO_LEAN_EXPORTS"]
fn statement_digest_matches_between_challenge_and_solution() {
    for t in ["T1", "T2"] {
        let f = fixture(t).expect(NEEDS_EXPORTS);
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
#[ignore = "needs PICO_LEAN_EXPORTS"]
fn solutions_check_and_commit_the_expected_bytes() {
    for t in ["T1", "T2"] {
        let f = fixture(t).expect(NEEDS_EXPORTS);
        let got = run(&f, load(&format!("{t}-solution")).unwrap()).unwrap();
        let want = PublicStatement::expected(&f.challenge, f.target, f.tree.root(), &f.w).unwrap();
        assert_eq!(got.encode(), want.encode(), "{t}");
        assert_eq!(PublicStatement::decode(&got.encode()).unwrap(), got);
    }
}

#[test]
#[ignore = "needs PICO_LEAN_EXPORTS"]
fn wrong_statement_checks_but_commits_other_bytes() {
    let f = fixture("T1").expect(NEEDS_EXPORTS);
    let got = run(&f, load("T1-wrongstmt").unwrap()).unwrap();
    let want = PublicStatement::expected(&f.challenge, f.target, f.tree.root(), &f.w).unwrap();
    assert_ne!(got.encode(), want.encode());
}

#[test]
#[ignore = "needs PICO_LEAN_EXPORTS"]
fn negative_variants_are_rejected() {
    for t in ["T1", "T2"] {
        let f = fixture(t).expect(NEEDS_EXPORTS);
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
#[ignore = "needs PICO_LEAN_EXPORTS"]
fn unclean_public_unit_is_not_loadable() {
    let mut f = fixture("T1").expect(NEEDS_EXPORTS);
    let solution = load("T1-solution").unwrap();
    let w = axiom_whitelist_from(&solution, &["propext"]).unwrap();
    f.tree = tree_from(&solution, &w, &[]);
    f.w = w;
    assert!(run(&f, solution).is_err());
}

/// The target may not be taken from the public environment.
#[test]
#[ignore = "needs PICO_LEAN_EXPORTS"]
fn public_target_is_rejected() {
    let f = fixture("T1").expect(NEEDS_EXPORTS);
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
    };
    let r = big_stack(move || check_export(&req, &solution, &w));
    assert!(matches!(r, Err(Error::Policy(_))), "{r:?}");
}

/// A kernel-special name (Nat.gcd's whole Nat block here: `Nat`) may not be private.
#[test]
#[ignore = "needs PICO_LEAN_EXPORTS"]
fn private_kernel_name_is_rejected() {
    let mut f = fixture("T1").expect(NEEDS_EXPORTS);
    let solution = load("T1-solution").unwrap();
    f.tree = tree_from(&solution, &f.w, &["Nat"]);
    let r = run(&f, solution);
    assert!(matches!(r, Err(Error::Policy(_))), "{r:?}");
}

/// Claiming a private unit public, a partly public block, or dropping entries fails.
#[test]
#[ignore = "needs PICO_LEAN_EXPORTS"]
fn witness_tampering_is_rejected() {
    let f = fixture("T1").expect(NEEDS_EXPORTS);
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
    };
    let mut b = s.encode();
    assert_eq!(PublicStatement::decode(&b).unwrap(), s);
    b.push(0);
    assert!(PublicStatement::decode(&b).is_err());
}

/// The statement as version 1 wrote it: the old encoder, kept to hold the new layout to it.
fn encode_statement_v1(s: &PublicStatement, verifier_challenge: &Digest32) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(&1u32.to_le_bytes());
    out.extend_from_slice(&s.checker_id);
    put_str(&mut out, &s.lean_export_format);
    put_str(&mut out, &s.target);
    out.extend_from_slice(&s.statement_digest);
    out.extend_from_slice(&s.public_env_root);
    out.extend_from_slice(&s.axiom_whitelist_digest);
    out.extend_from_slice(verifier_challenge);
    out
}

/// Version 2 of the statement is version 1 with the version number changed and the verifier
/// challenge, its last field, removed. Every other field keeps its place and its encoding, and
/// the old layout, with the challenge, is refused.
#[test]
fn statement_layout_is_version_1_without_the_challenge() {
    assert_eq!(FORMAT_VERSION, 2);
    let long = "x".repeat(300);
    for target in ["", "Foo.bar", "«a.b».c", long.as_str()] {
        let s = PublicStatement {
            format_version: FORMAT_VERSION,
            checker_id: [0xa1; 32],
            lean_export_format: LEAN_EXPORT_FORMAT.into(),
            target: target.into(),
            statement_digest: [0xb2; 32],
            public_env_root: [0xc3; 32],
            axiom_whitelist_digest: [0xd4; 32],
        };
        let challenge = [0xe5; 32];
        let (new, old) = (s.encode(), encode_statement_v1(&s, &challenge));
        let t = target.len();
        assert_eq!((new.len(), old.len()), (145 + t, 177 + t));

        // The only differences: the version, and the field at the end of the old layout.
        assert_eq!(new[..4], 2u32.to_le_bytes());
        assert_eq!(old[..4], 1u32.to_le_bytes());
        assert_eq!(new[4..], old[4..old.len() - 32]);
        assert_eq!(old[old.len() - 32..], challenge);

        // Field by field, at the offsets both versions share.
        assert_eq!(new[4..36], s.checker_id);
        assert_eq!(new[36..40], 5u32.to_le_bytes());
        assert_eq!(&new[40..45], b"3.1.0");
        assert_eq!(new[45..49], (t as u32).to_le_bytes());
        assert_eq!(&new[49..49 + t], target.as_bytes());
        assert_eq!(new[49 + t..81 + t], s.statement_digest);
        assert_eq!(new[81 + t..113 + t], s.public_env_root);
        assert_eq!(new[113 + t..145 + t], s.axiom_whitelist_digest);

        // Neither layout reads as the other.
        assert_eq!(PublicStatement::decode(&new).unwrap(), s);
        assert_eq!(
            PublicStatement::decode(&old),
            Err(Error::Decode("unknown format_version 1".into()))
        );
        let mut old_as_new = old.clone();
        old_as_new[..4].copy_from_slice(&2u32.to_le_bytes());
        assert_eq!(
            PublicStatement::decode(&old_as_new),
            Err(Error::Decode("trailing bytes".into()))
        );
        let mut new_as_old = new.clone();
        new_as_old[..4].copy_from_slice(&1u32.to_le_bytes());
        assert_eq!(
            PublicStatement::decode(&new_as_old),
            Err(Error::Decode("unknown format_version 1".into()))
        );
    }
}

/// The request lost its last field, the verifier challenge, and nothing else: the new encoding
/// is the old one without its last 32 bytes, and the decoder refuses the old one.
#[test]
fn request_layout_is_the_old_one_without_the_challenge() {
    #[derive(serde::Serialize)]
    struct OldRequest {
        target: String,
        axiom_whitelist: Vec<AxiomSpec>,
        public_env_root: Digest32,
        verifier_challenge: Digest32,
    }
    let req = GuestRequest {
        target: "Foo.bar".into(),
        axiom_whitelist: vec![AxiomSpec {
            name: "propext".into(),
            digest: [3; 32],
        }],
        public_env_root: [9; 32],
    };
    let old = bincode::serialize(&OldRequest {
        target: req.target.clone(),
        axiom_whitelist: req.axiom_whitelist.clone(),
        public_env_root: req.public_env_root,
        verifier_challenge: [8; 32],
    })
    .unwrap();
    let new = bincode::serialize(&req).unwrap();
    assert_eq!(old.len(), new.len() + 32);
    assert_eq!(old[..new.len()], new[..]);
    assert_eq!(old[new.len()..], [8; 32]);
    assert_eq!(decode_request(&new).unwrap(), req);
    assert!(matches!(decode_request(&old), Err(Error::Decode(_))));

    // The layout itself: lengths and counts as u64, digests as raw bytes.
    let mut want = Vec::new();
    want.extend_from_slice(&7u64.to_le_bytes());
    want.extend_from_slice(b"Foo.bar");
    want.extend_from_slice(&1u64.to_le_bytes());
    want.extend_from_slice(&7u64.to_le_bytes());
    want.extend_from_slice(b"propext");
    want.extend_from_slice(&[3; 32]);
    want.extend_from_slice(&[9; 32]);
    assert_eq!(new, want);
}

#[test]
fn guest_input_round_trips() {
    let req = GuestRequest {
        target: "A.b".into(),
        axiom_whitelist: vec![],
        public_env_root: [9; 32],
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
    // A probe for a person to run, not a test: nothing to do unless it is asked for.
    let Ok(size) = std::env::var("PROBE_STACK") else {
        return;
    };
    let size: usize = size.parse().unwrap();
    for t in ["T1", "T2"] {
        let f = fixture(t).expect(NEEDS_EXPORTS);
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
}

/// The same forgery through the whole check: a witness claiming an empty tree.
#[test]
#[ignore = "needs PICO_LEAN_EXPORTS"]
fn an_empty_tree_claimed_by_the_witness_is_refused_by_the_check() {
    use crate::merkle::NonMembershipProof;
    let forged = NonMembershipProof {
        left: None,
        right: None,
    };
    let f = fixture("T1").expect(NEEDS_EXPORTS);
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
#[ignore = "needs PICO_LEAN_EXPORTS"]
fn display_names_read_back_to_their_keys() {
    for t in ["T1-solution", "T2-solution"] {
        let e = load(t).expect(NEEDS_EXPORTS);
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
    let r = PublicStatement::expected(e, "t", [0; 32], &w);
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
    writeln!(
        ndjson,
        r#"{{"const":{{"name":9,"us":[]}},"ie":{big2_const}}}"#
    )
    .unwrap();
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
    writeln!(
        ndjson,
        r#"{{"const":{{"name":8,"us":[]}},"ie":{big1_const}}}"#
    )
    .unwrap();
    writeln!(
        ndjson,
        r#"{{"const":{{"name":10,"us":[]}},"ie":{let_const}}}"#
    )
    .unwrap();
    writeln!(
        ndjson,
        r#"{{"app":{{"arg":{big1_const},"fn":12}},"ie":{eq1}}}"#
    )
    .unwrap();
    writeln!(
        ndjson,
        r#"{{"app":{{"arg":{let_const},"fn":{eq1}}},"ie":{thm_ty}}}"#
    )
    .unwrap();
    writeln!(
        ndjson,
        r#"{{"app":{{"arg":{big2_const},"fn":16}},"ie":{thm_val}}}"#
    )
    .unwrap();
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
    assert_eq!(stmt.target, "target");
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
fn units_follow_declaration_order_with_mixed_inductives_and_defs() {
    // Regression test for mixed singleton + multi-declaration inductive units:
    // - Public: `True` inductive block (`True`, `True.intro`, `True.rec`)
    // - Private: `def PrivProp : Prop := True`
    // - Private: `inductive Wrap : Type | mk : PrivProp -> Wrap` (declared AFTER `PrivProp` and
    //   depending directly on `PrivProp`)
    // - Private: `theorem target : True := Wrap.rec (fun _ => True) id (Wrap.mk True.intro)`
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
        a.units.iter().map(|&(s, e, _)| (s, e)).collect::<Vec<_>>(),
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
    };

    let single_bin = encode_export(&pruned.export).unwrap();
    let single_wit = crate::encode_witness(&pruned.witness);
    let (single_ef, single_fmt) = parse_export_binary(&single_bin).unwrap();
    let stmt =
        crate::check_parsed_export_raw_witness(&base_req, single_ef, &single_fmt, single_wit)
            .unwrap();
    assert_eq!(
        stmt,
        check_export(&base_req, &pruned.export, &pruned.witness).unwrap()
    );

    // Split the 3 private units (PrivProp, Wrap, target) into 2 leaves:
    // Leaf 0 (0..2): public True, establishes PrivProp + Wrap (target absent).
    // Leaf 1 (2..3): public True, assumes PrivProp + Wrap, establishes target.
    let salt0 = [0x11u8; 32];
    let salt1 = [0x22u8; 32];
    let leaf0 = crate::pubenv::prune_for_leaf(&pruned.export, &tree, 0..2).unwrap();
    let leaf1 = crate::pubenv::prune_for_leaf(&pruned.export, &tree, 2..3).unwrap();

    // Verify LeafSlicer produces byte-for-byte identical exports and witnesses across all cuts
    // and wanted filters (including theorem stubbing when an earlier private theorem is assumed).
    let slicer = crate::pubenv::LeafSlicer::new(&pruned.export, &tree).unwrap();
    for range in [0..1, 0..2, 1..2, 1..3, 2..3, 0..3] {
        let s_full = slicer.prune_leaf(range.clone(), None).unwrap();
        let ref_full = crate::pubenv::prune_for_leaf(&pruned.export, &tree, range.clone()).unwrap();
        assert_eq!(s_full.export, ref_full.export);
        assert_eq!(s_full.witness, ref_full.witness);

        let mut wanted = std::collections::HashSet::new();
        wanted.insert(name_key_of_str("True"));
        wanted.insert(name_key_of_str("Wrap"));
        let s_kept = slicer.prune_leaf(range.clone(), Some(&wanted)).unwrap();
        let ref_kept =
            crate::pubenv::prune_for_leaf_keeping(&pruned.export, &tree, range, &wanted).unwrap();
        assert_eq!(s_kept.export, ref_kept.export);
        assert_eq!(s_kept.witness, ref_kept.witness);
    }

    for (lp, salt) in [(&leaf0, &salt0), (&leaf1, &salt1)] {
        let bin = encode_export(&lp.export).unwrap();
        let raw_w = crate::encode_leaf_witness(&lp.witness);
        let expected = crate::check_leaf(&base_req, &bin, &lp.witness, salt).unwrap();
        let (lef, lfmt) = parse_export_binary(&bin).unwrap();
        let got = crate::check_parsed_leaf_raw_witness(&base_req, lef, &lfmt, raw_w, salt).unwrap();
        assert_eq!(got, expected.record);
    }

    // Wire-format & semantic tampering parity on Leaf 1 (exercises Public + Assumed + Established).
    let bin1 = encode_export(&leaf1.export).unwrap();
    let valid_w1 = leaf1.witness.clone();
    let valid_raw1 = crate::encode_leaf_witness(&valid_w1);
    let run_raw1 = |raw: Vec<u8>| {
        let (lef, lfmt) = parse_export_binary(&bin1).unwrap();
        crate::check_parsed_leaf_raw_witness(&base_req, lef, &lfmt, raw, &salt1)
    };

    let mut bad_magic = valid_raw1.clone();
    bad_magic[3] = 99;
    assert!(matches!(run_raw1(bad_magic), Err(Error::Decode(_))));
    assert!(matches!(
        run_raw1(valid_raw1[..valid_raw1.len() - 1].to_vec()),
        Err(Error::Decode(_))
    ));
    let mut trailing = valid_raw1.clone();
    trailing.push(0);
    assert!(matches!(run_raw1(trailing), Err(Error::Decode(_))));

    let mut bad_cases: Vec<crate::LeafWitness> = Vec::new();
    // 1. Duplicate public entry
    let mut w = valid_w1.clone();
    w.public.push(w.public[0].clone());
    bad_cases.push(w);
    // 2. Duplicate assumed entry
    let mut w = valid_w1.clone();
    w.assumed.push(w.assumed[0].clone());
    bad_cases.push(w);
    // 3. Duplicate established entry
    let mut w = valid_w1.clone();
    w.established.push(w.established[0].clone());
    bad_cases.push(w);
    // 4. Missing established entry
    let mut w = valid_w1.clone();
    w.established.pop();
    bad_cases.push(w);
    // 5. Partly public inductive block (move True.rec from public to assumed)
    let mut w = valid_w1.clone();
    let (true_rec_k, _) = w.public.pop().unwrap();
    w.assumed.push(true_rec_k);
    bad_cases.push(w);
    // 6. Partly assumed inductive block (move Wrap.rec from assumed to established)
    let mut w = valid_w1.clone();
    let wrap_rec_k = w.assumed.pop().unwrap();
    w.established
        .push((wrap_rec_k, valid_w1.established[0].1.clone()));
    bad_cases.push(w);
    // 7. Unused extra public entry
    let mut w = valid_w1.clone();
    w.public
        .push((name_key_of_str("nonexistent"), w.public[0].1.clone()));
    bad_cases.push(w);
    // 8. Unused extra assumed entry
    let mut w = valid_w1.clone();
    w.assumed.push(name_key_of_str("nonexistent"));
    bad_cases.push(w);
    // 9. Unused extra established entry
    let mut w = valid_w1.clone();
    w.established
        .push((name_key_of_str("nonexistent"), w.established[0].1.clone()));
    bad_cases.push(w);
    // 10. Declaration present in both assumed and established
    let mut w = valid_w1.clone();
    w.assumed.push(w.established[0].0.clone());
    bad_cases.push(w);
    // 11. Tampered membership sibling
    let mut w = valid_w1.clone();
    w.public[0].1.siblings[0][0] ^= 1;
    bad_cases.push(w);
    // 12. Tampered non-membership neighbor
    let mut w = valid_w1.clone();
    if let Some(ref mut left) = w.established[0].1.left {
        left.digest[0] ^= 1;
    } else if let Some(ref mut right) = w.established[0].1.right {
        right.digest[0] ^= 1;
    }
    bad_cases.push(w);

    for bad_w in bad_cases {
        let expected_err = crate::check_leaf(&base_req, &bin1, &bad_w, &salt1).unwrap_err();
        let got_err = run_raw1(crate::encode_leaf_witness(&bad_w)).unwrap_err();
        assert_eq!(got_err, expected_err);
    }

    // Kernel-special units (`KERNEL_NAMES`) must stay in `LeafSlicer::prune_leaf` even when
    // `wanted` omits them, byte-for-byte matching `prune_for_leaf_keeping` on `Str.ndjson`.
    let str_export = include_bytes!("../tests/split/Str.ndjson");
    let str_env = crate::pubenv::build_public_env_with(str_export, None, false).unwrap();
    let str_public: Vec<EnvLeaf> = str_env
        .tree
        .leaves()
        .iter()
        .filter(|leaf| !leaf.name.split('.').any(|part| part == "Priv"))
        .cloned()
        .collect();
    let str_tree = PublicEnvTree::new(str_public).unwrap();
    let str_guest = crate::pubenv::prune_for_guest(str_export, &str_tree).unwrap();
    let str_slicer = crate::pubenv::LeafSlicer::new(&str_guest.export, &str_tree).unwrap();
    let empty_wanted = std::collections::HashSet::new();
    for range in [0..1, 1..2, 2..3, 0..2, 1..3, 0..3] {
        let s_out = str_slicer
            .prune_leaf(range.clone(), Some(&empty_wanted))
            .unwrap();
        let ref_out = crate::pubenv::prune_for_leaf_keeping(
            &str_guest.export,
            &str_tree,
            range,
            &empty_wanted,
        )
        .unwrap();
        assert_eq!(s_out.export, ref_out.export);
        assert_eq!(s_out.witness, ref_out.witness);
    }
}

#[test]
fn aggregate_raw_matches_decode_and_aggregate_on_valid_and_invalid_inputs() {
    use crate::split::{
        aggregate, aggregate_raw, decode_agg_request, AggLeaf, AggRequest, LeafProgram, ListEntry,
        TargetReport,
    };

    let programs = [LeafProgram {
        leaf_id: [1, 2, 3, 4, 5, 6, 7, 8],
        checker_id: [0x11; 32],
    }];
    let k1 = name_key_of_str("Priv.a");
    let k2 = name_key_of_str("Priv.b");
    let k3 = name_key_of_str("Priv.goal");
    let valid = AggRequest {
        checker: 0,
        target: "Priv.goal".into(),
        public_env_root: [0x22; 32],
        axiom_whitelist_digest: [0x33; 32],
        leaves: vec![
            AggLeaf {
                assumed: vec![],
                established: vec![
                    ListEntry {
                        key: k1.clone(),
                        digest: [0xa1; 32],
                    },
                    ListEntry {
                        key: k2.clone(),
                        digest: [0xa2; 32],
                    },
                ],
                target: None,
                salt: [0x41; 32],
            },
            AggLeaf {
                assumed: vec![ListEntry {
                    key: k1.clone(),
                    digest: [0xa1; 32],
                }],
                established: vec![ListEntry {
                    key: k3.clone(),
                    digest: [0xa3; 32],
                }],
                target: Some(TargetReport {
                    index: 0,
                    statement_digest: [0x55; 32],
                }),
                salt: [0x42; 32],
            },
        ],
    };

    let check_parity = |progs: &[LeafProgram], raw: &[u8]| {
        let expected = decode_agg_request(raw).and_then(|req| aggregate(progs, &req));
        let got = aggregate_raw(progs, raw);
        assert_eq!(got, expected);
    };

    let valid_bytes = valid.encode();
    check_parity(&programs, &valid_bytes);
    assert!(aggregate_raw(&programs, &valid_bytes).is_ok());

    // Framing / decode errors (including bad magic, truncated, trailing bytes, invalid checker + trailing)
    let mut bad_magic = valid_bytes.clone();
    bad_magic[0] ^= 1;
    check_parity(&programs, &bad_magic);
    check_parity(&programs, &valid_bytes[..valid_bytes.len() - 1]);
    let mut trailing = valid_bytes.clone();
    trailing.push(0);
    check_parity(&programs, &trailing);
    // Decode error must still take precedence over Policy error when checker is invalid + trailing bytes.
    let mut bad_checker_and_trailing = valid.clone();
    bad_checker_and_trailing.checker = 9;
    let mut bct = bad_checker_and_trailing.encode();
    bct.push(0);
    check_parity(&programs, &bct);

    // Policy & witness errors
    let mut bad_checker = valid.clone();
    bad_checker.checker = 1;
    check_parity(&programs, &bad_checker.encode());

    let non_canon_progs = [LeafProgram {
        leaf_id: [0x7f00_0001, 0, 0, 0, 0, 0, 0, 0],
        checker_id: [0x11; 32],
    }];
    check_parity(&non_canon_progs, &valid_bytes);

    let mut dup_est = valid.clone();
    dup_est.leaves[1].established.push(ListEntry {
        key: k1.clone(),
        digest: [0xa1; 32],
    });
    check_parity(&programs, &dup_est.encode());

    let mut bad_digest = valid.clone();
    bad_digest.leaves[1].assumed[0].digest[0] ^= 1;
    check_parity(&programs, &bad_digest.encode());

    let mut dup_assumed = valid.clone();
    dup_assumed.leaves[1].assumed.push(ListEntry {
        key: k1.clone(),
        digest: [0xa1; 32],
    });
    check_parity(&programs, &dup_assumed.encode());

    let mut missing_assumed = valid.clone();
    missing_assumed.leaves[1].assumed[0].key = name_key_of_str("Priv.unknown");
    check_parity(&programs, &missing_assumed.encode());

    let mut no_target = valid.clone();
    no_target.leaves[1].target = None;
    check_parity(&programs, &no_target.encode());

    let mut wrong_target_idx = valid.clone();
    wrong_target_idx.leaves[1].target = Some(TargetReport {
        index: 1,
        statement_digest: [0x55; 32],
    });
    check_parity(&programs, &wrong_target_idx.encode());

    let mut empty_est = valid.clone();
    empty_est.leaves[0].established.clear();
    check_parity(&programs, &empty_est.encode());
}

/// The Merkle checks the guests call, which read a proof from the witness bytes, against the
/// checks of a decoded proof.
mod raw_merkle {
    use super::*;
    use crate::merkle::{
        verify_membership, verify_membership_raw, verify_non_membership_raw_cached, NeighborCache,
        NeighborProof, NonMembershipProof, RawNeighbor, MAX_LEAVES,
    };

    /// A tree of `n` leaves whose keys are the bytes 1, 3, 5, ...: the even bytes are absent.
    fn odd_tree(n: u8) -> PublicEnvTree {
        let leaf = |i: u8| EnvLeaf {
            name: i.to_string(),
            key: vec![2 * i + 1],
            digest: [i; 32],
            axioms_ok: !i.is_multiple_of(3),
        };
        PublicEnvTree::new((0..n).map(leaf).collect()).unwrap()
    }

    /// The claimed leaf counts: the tree's own, its neighbours, and counts no tree has.
    fn leaf_counts(n: u64) -> impl Iterator<Item = u64> {
        let mut counts = vec![
            n,
            n + 1,
            n.wrapping_sub(1),
            0,
            1,
            16,
            MAX_LEAVES + 1,
            u64::MAX,
        ];
        counts.sort();
        counts.dedup();
        counts.into_iter()
    }

    /// A neighbour as the witness holds it, with its bytes there after the presence flag.
    struct Neighbor {
        decoded: NeighborProof,
        bytes: Vec<u8>,
    }

    impl Neighbor {
        fn new(decoded: NeighborProof) -> Self {
            let mut bytes = Vec::new();
            crate::wire::neighbor(&mut bytes, &Some(decoded.clone()));
            bytes.remove(0);
            Self { decoded, bytes }
        }

        fn raw(&self) -> (RawNeighbor<'_>, &[u8]) {
            let siblings_count = self.decoded.proof.siblings.len();
            let siblings = self.bytes.len() - 32 * siblings_count;
            let raw = RawNeighbor {
                key: &self.decoded.key,
                digest: &self.decoded.digest,
                axioms_ok: self.decoded.axioms_ok,
                index: self.decoded.proof.index,
                siblings_count,
                siblings_bytes: &self.bytes[siblings..],
            };
            (raw, &self.bytes)
        }
    }

    /// No neighbour, and every leaf of the tree as one: as it is, and with one part changed.
    fn neighbors(tree: &PublicEnvTree) -> Vec<Option<Neighbor>> {
        let mut out = vec![None];
        for leaf in tree.leaves() {
            let honest = NeighborProof {
                key: leaf.key.clone(),
                digest: leaf.digest,
                axioms_ok: leaf.axioms_ok,
                proof: tree.membership(&leaf.key).unwrap(),
            };
            let mut with = |change: &dyn Fn(&mut NeighborProof)| {
                let mut changed = honest.clone();
                change(&mut changed);
                out.push(Some(Neighbor::new(changed)));
            };
            with(&|_| {});
            for bit in 0..4 {
                with(&|n| n.proof.index ^= 1 << bit);
            }
            with(&|n| n.key[0] -= 1);
            with(&|n| n.key.push(0));
            with(&|n| n.digest[31] ^= 1);
            with(&|n| n.axioms_ok = !n.axioms_ok);
            with(&|n| n.proof.siblings.push([0; 32]));
            with(&|n| {
                n.proof.siblings.pop();
            });
            with(&|n| {
                if let Some(sibling) = n.proof.siblings.last_mut() {
                    sibling[0] ^= 1;
                }
            });
        }
        out
    }

    /// Every pair of neighbours, honest or changed or absent, for every key and leaf count. The
    /// check of the bytes, with an empty cache and with the cache all the proofs before it went
    /// through, accepts what the check of the decoded proof accepts: a proof under the tree's
    /// own leaf count, for a key the tree does not hold, and one for each such key.
    #[test]
    fn non_membership_from_bytes_is_the_decoded_check() {
        for n in 0..=5u8 {
            let tree = odd_tree(n);
            let root = tree.root();
            let neighbors = neighbors(&tree);
            let pairs = || {
                neighbors
                    .iter()
                    .flat_map(|l| neighbors.iter().map(move |r| (l, r)))
            };
            let mut proved = std::collections::BTreeSet::new();
            for leaf_count in leaf_counts(n.into()) {
                let mut cache = NeighborCache::new();
                for (left, right) in pairs() {
                    let decoded = NonMembershipProof {
                        left: left.as_ref().map(|n| n.decoded.clone()),
                        right: right.as_ref().map(|n| n.decoded.clone()),
                    };
                    let left = left.as_ref().map(Neighbor::raw);
                    let right = right.as_ref().map(Neighbor::raw);
                    for key in (0..=2 * n).map(|key| [key]) {
                        let want = verify_non_membership(&root, leaf_count, &key, &decoded);
                        for cache in [&mut NeighborCache::new(), &mut cache] {
                            let raw = verify_non_membership_raw_cached(
                                &root, leaf_count, &key, left, right, cache,
                            );
                            assert_eq!(raw, want);
                        }
                        if want {
                            assert_eq!(leaf_count, u64::from(n));
                            proved.insert(key[0]);
                        }
                    }
                }
            }
            assert!(proved.into_iter().eq((0..=2 * n).step_by(2)));
        }
    }

    /// The path of every leaf under every claimed index, leaf count and axiom flag, and with a
    /// sibling more or less: the check of the bytes and the check of the decoded path accept the
    /// leaf's own path under its own index, flag and leaf count, and nothing else.
    #[test]
    fn membership_from_bytes_is_the_decoded_check() {
        for n in 1..=9u8 {
            let tree = odd_tree(n);
            for (at, leaf) in tree.leaves().iter().enumerate() {
                let honest = tree.membership(&leaf.key).unwrap();
                let (mut longer, mut shorter) = (honest.clone(), honest.clone());
                longer.siblings.push([0; 32]);
                shorter.siblings.pop();
                for (leaf_count, index, axioms_ok) in leaf_counts(n.into())
                    .flat_map(|c| (0..20).flat_map(move |i| [(c, i, true), (c, i, false)]))
                {
                    for path in [&honest, &longer, &shorter] {
                        let mut path = path.clone();
                        path.index = index;
                        let raw = verify_membership_raw(
                            &tree.root(),
                            leaf_count,
                            &leaf.key,
                            &leaf.digest,
                            axioms_ok,
                            index,
                            path.siblings.len(),
                            &path.siblings.concat(),
                        );
                        let decoded = verify_membership(
                            &tree.root(),
                            leaf_count,
                            &leaf.key,
                            &leaf.digest,
                            axioms_ok,
                            &path,
                        );
                        assert_eq!(raw, decoded);
                        let own = leaf_count == u64::from(n)
                            && index == at as u64
                            && axioms_ok == leaf.axioms_ok
                            && path.siblings == honest.siblings;
                        assert_eq!(raw, own);
                    }
                }
            }
        }
    }
}

#[cfg(feature = "host")]
#[test]
fn parallel_merkle_tree_and_verified_leaves_match_single_threaded() {
    let mut leaves: Vec<EnvLeaf> = (0..10_000u32)
        .rev()
        .map(|i| {
            let name = format!("Pkg.Mod.decl_{i:05}");
            let mut digest = [0u8; 32];
            digest[..4].copy_from_slice(&i.to_le_bytes());
            EnvLeaf {
                key: name_key_of_str(&name),
                name,
                digest,
                axioms_ok: i % 7 != 0,
            }
        })
        .collect();

    crate::set_host_threads(1);
    let seq_tree = PublicEnvTree::new(leaves.clone()).unwrap();
    crate::set_host_threads(8);
    let par_tree = PublicEnvTree::new(leaves.clone()).unwrap();
    // Pre-sorted fast-path must match unsorted construction bit-for-bit.
    let presorted_tree = PublicEnvTree::new(seq_tree.leaves().to_vec()).unwrap();
    assert_eq!(seq_tree.root(), par_tree.root());
    assert_eq!(seq_tree.root(), presorted_tree.root());

    for probe in [
        "Pkg.Mod.decl_00000",
        "Pkg.Mod.decl_04096",
        "Pkg.Mod.decl_09999",
    ] {
        let key = name_key_of_str(probe);
        assert_eq!(seq_tree.membership(&key), par_tree.membership(&key));
    }
    for missing in ["Pkg.Mod.decl_00000_x", "Pkg.Mod.zz"] {
        let key = name_key_of_str(missing);
        assert_eq!(seq_tree.non_membership(&key), par_tree.non_membership(&key));
    }

    let sorted_env = crate::pubenv::cache::PublicEnv {
        root: par_tree.root(),
        export_format: "3.1.0".into(),
        axiom_whitelist: vec![],
        modules: vec!["Pkg.Mod".into()],
        leaves: par_tree.leaves().to_vec(),
    };
    let borrowed = sorted_env.verified_leaves().unwrap();
    assert!(matches!(borrowed, std::borrow::Cow::Borrowed(_)));
    assert_eq!(borrowed.len(), 10_000);

    // Unsorted in-memory PublicEnv falls back cleanly to owned sorted leaves.
    let unsorted_env = crate::pubenv::cache::PublicEnv {
        leaves: leaves.clone(),
        ..crate::pubenv::cache::PublicEnv {
            root: par_tree.root(),
            export_format: "3.1.0".into(),
            axiom_whitelist: vec![],
            modules: vec!["Pkg.Mod".into()],
            leaves: vec![],
        }
    };
    let owned = unsorted_env.verified_leaves().unwrap();
    assert_eq!(&*owned, par_tree.leaves());

    // Corrupted root is rejected by verified_leaves without cloning leaves.
    let mut bad_root_env = sorted_env;
    bad_root_env.root[0] ^= 1;
    assert!(bad_root_env.verified_leaves().is_err());

    // Duplicate key is rejected in both sorted and unsorted paths.
    leaves.push(leaves[0].clone());
    assert!(PublicEnvTree::new(leaves).is_err());
    crate::set_host_threads(0);
}

#[cfg(feature = "host")]
#[test]
fn parallel_strip_unsafe_and_prune_with_binary_parity() {
    use std::fmt::Write;

    // Build a > 1.2 MiB export exercising multi-chunk parallel `strip_unsafe`.
    let mut big = String::with_capacity(1_400_000);
    writeln!(
        big,
        r#"{{"meta":{{"exporter":{{"name":"lean4export","version":"3.1.0"}},"format":{{"version":"3.1.0"}},"lean":{{"githash":"0","version":"4.36.0"}}}}}}"#
    )
    .unwrap();
    writeln!(big, r#"{{"ie":0,"sort":0}}"#).unwrap();
    for i in 1..=12_000u32 {
        writeln!(
            big,
            r#"{{"in":{i},"str":{{"pre":0,"str":"long_decl_identifier_{i:06}"}}}}"#
        )
        .unwrap();
        if i % 5 == 0 {
            writeln!(
                big,
                r#"{{"def":{{"all":[{i}],"hints":"opaque","levelParams":[],"name":{i},"safety":"unsafe","type":0,"value":0}}}}"#
            )
            .unwrap();
        } else {
            writeln!(
                big,
                r#"{{"def":{{"all":[{i}],"hints":"opaque","levelParams":[],"name":{i},"safety":"safe","type":0,"value":0}}}}"#
            )
            .unwrap();
        }
    }
    assert!(big.len() > (1 << 20));

    crate::set_host_threads(1);
    let (seq_clean, seq_dropped) = crate::canon::strip_unsafe(big.as_bytes()).unwrap();
    crate::set_host_threads(8);
    let (par_clean, par_dropped) = crate::canon::strip_unsafe(big.as_bytes()).unwrap();
    assert_eq!(seq_dropped, 2_400);
    assert_eq!(par_dropped, seq_dropped);
    assert_eq!(par_clean, seq_clean);

    // Verify `prune_for_guest_with_binary` matches single-threaded `prune_for_guest` +
    // `encode_export` byte-for-byte on `Str.ndjson`.
    let str_export = include_bytes!("../tests/split/Str.ndjson");
    let str_env = crate::pubenv::build_public_env_with(str_export, None, false).unwrap();
    let str_public: Vec<EnvLeaf> = str_env
        .tree
        .leaves()
        .iter()
        .filter(|leaf| !leaf.name.split('.').any(|part| part == "Priv"))
        .cloned()
        .collect();
    let str_tree = PublicEnvTree::new(str_public).unwrap();

    crate::set_host_threads(1);
    let seq_pruned = crate::pubenv::prune_for_guest_with_binary(str_export, &str_tree).unwrap();
    crate::set_host_threads(8);
    let par_pruned = crate::pubenv::prune_for_guest_with_binary(str_export, &str_tree).unwrap();
    crate::set_host_threads(0);

    assert_eq!(seq_pruned.export, par_pruned.export);
    assert_eq!(seq_pruned.export_bin, par_pruned.export_bin);
    assert_eq!(seq_pruned.witness, par_pruned.witness);
    assert_eq!(
        par_pruned.export_bin,
        encode_export(&par_pruned.export).unwrap()
    );
}
