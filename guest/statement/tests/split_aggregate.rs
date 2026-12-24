//! The aggregator's walk, on lists written by hand: what it refuses, what it accepts, and that
//! its claims name exactly the records rebuilt from the lists it was given.

use pico_lean_statement::{
    aggregate_raw, checker_id_split, decode_agg_request, decode_leaf_witness, encode_leaf_witness,
    leaf_id_is_canonical, list_digest, name_key_of_str, split_context, AggLeaf, AggRequest,
    Aggregated, Error, LeafProgram, LeafRecord, LeafWitness, ListEntry, ListKind, MembershipProof,
    NeighborProof, NonMembershipProof, TargetReport,
};

const LEAF_ID: [u32; 8] = [1, 2, 3, 4, 5, 6, 7, 8];
const ROOT: [u8; 32] = [0xc3; 32];
const WHITELIST: [u8; 32] = [0xd4; 32];

fn programs() -> [LeafProgram; 1] {
    [LeafProgram {
        leaf_id: LEAF_ID,
        checker_id: checker_id_split(),
    }]
}

/// The entry of the declaration `name` with a unit digest of `d` bytes.
fn e(name: &str, d: u8) -> ListEntry {
    ListEntry {
        key: name_key_of_str(name),
        digest: [d; 32],
    }
}

/// A leaf that assumes and establishes these entries and reports nothing.
fn leaf(assumed: &[ListEntry], established: &[ListEntry]) -> AggLeaf {
    AggLeaf {
        assumed: assumed.to_vec(),
        established: established.to_vec(),
        target: None,
        salt: [established.len() as u8; 32],
    }
}

/// The same, reporting its established entry `index` as the target, with a statement digest
/// of `s` bytes.
fn reporting(assumed: &[ListEntry], established: &[ListEntry], index: u32, s: u8) -> AggLeaf {
    AggLeaf {
        target: Some(TargetReport {
            index,
            statement_digest: [s; 32],
        }),
        ..leaf(assumed, established)
    }
}

fn request(target: &str, leaves: Vec<AggLeaf>) -> AggRequest {
    AggRequest {
        checker: 0,
        target: target.into(),
        public_env_root: ROOT,
        axiom_whitelist_digest: WHITELIST,
        leaves,
    }
}

/// The walk over a decoded request, and beside it the one the aggregator guest calls, which
/// reads the request as bytes: the two must give the same claims and statement or the same error.
fn aggregate(programs: &[LeafProgram], request: &AggRequest) -> Result<Aggregated, Error> {
    let decoded = pico_lean_statement::aggregate(programs, request);
    assert_eq!(aggregate_raw(programs, &request.encode()), decoded);
    decoded
}

fn run(target: &str, leaves: Vec<AggLeaf>) -> Result<Aggregated, Error> {
    aggregate(&programs(), &request(target, leaves))
}

fn refused(target: &str, leaves: Vec<AggLeaf>, why: &str) {
    match run(target, leaves) {
        Err(e) => assert!(e.to_string().contains(why), "{e}, expected: {why}"),
        Ok(_) => panic!("accepted, expected: {why}"),
    }
}

/// The record a leaf run with these lists commits, under the context of the test request.
fn record_of(l: &AggLeaf) -> LeafRecord {
    LeafRecord {
        context: split_context(&checker_id_split(), &ROOT, &WHITELIST),
        assumed_commitment: list_digest(ListKind::Assumed, &l.assumed),
        established_commitment: list_digest(ListKind::Established, &l.established),
        target: l.target,
        salt: l.salt,
    }
}

/// A proof in three leaves: definitions, a lemma that uses them, the target that uses both.
fn three_leaves() -> Vec<AggLeaf> {
    vec![
        leaf(&[], &[e("P.f", 1), e("P.g", 2)]),
        leaf(&[e("P.f", 1)], &[e("P.lemma", 3)]),
        reporting(
            &[e("P.g", 2), e("P.lemma", 3)],
            &[e("P.aux", 4), e("P.t", 5)],
            1,
            9,
        ),
    ]
}

#[test]
fn an_honest_walk_claims_every_record_and_commits_the_statement() {
    let leaves = three_leaves();
    let got = run("P.t", leaves.clone()).unwrap();
    assert_eq!(got.claims.len(), 3);
    for (claim, l) in got.claims.iter().zip(&leaves) {
        assert_eq!(claim.leaf_id, LEAF_ID);
        assert_eq!(claim.record_digest, record_of(l).digest());
    }
    assert_eq!(got.statement.target, "P.t");
    assert_eq!(got.statement.statement_digest, [9; 32]);
    assert_eq!(got.statement.checker_id, checker_id_split());
    assert_eq!(got.statement.public_env_root, ROOT);
    assert_eq!(got.statement.axiom_whitelist_digest, WHITELIST);
}

/// An assumed declaration that no earlier leaf established: never established at all; a leaf
/// placed before the one whose declarations it assumes; a leaf dropped that a later one needs.
#[test]
fn an_assumption_no_earlier_leaf_established_is_refused() {
    let why = "no earlier leaf established";
    // Never established: the pattern of a false lemma that nobody checks.
    let mut l = three_leaves();
    l[2].assumed.push(e("P.Bad", 7));
    refused("P.t", l, why);
    // Out of order: the second leaf first.
    let mut l = three_leaves();
    l.swap(0, 1);
    refused("P.t", l, why);
    // The last leaf first.
    let mut l = three_leaves();
    l.rotate_right(1);
    refused("P.t", l, why);
    // A leaf dropped whose declarations a later one assumes.
    let mut l = three_leaves();
    l.remove(1);
    refused("P.t", l, why);
    let mut l = three_leaves();
    l.remove(0);
    refused("P.t", l, why);
    // A leaf cannot assume what it establishes itself.
    refused(
        "P.t",
        vec![reporting(&[e("P.t", 5)], &[e("P.t", 5)], 0, 9)],
        why,
    );
}

/// Two leaves that each assume the other's declaration, in both orders, and a cycle of three:
/// each could "prove" `False` from the other's. An aggregator that inserted every established
/// list before it looked up any assumed list would accept them.
#[test]
fn leaves_that_assume_each_other_are_refused() {
    let why = "no earlier leaf established";
    let x = reporting(&[e("P.y", 2)], &[e("P.x", 1)], 0, 9);
    let y = leaf(&[e("P.x", 1)], &[e("P.y", 2)]);
    refused("P.x", vec![x.clone(), y.clone()], why);
    refused("P.x", vec![y, x], why);
    let a = reporting(&[e("P.c", 3)], &[e("P.a", 1)], 0, 9);
    let b = leaf(&[e("P.a", 1)], &[e("P.b", 2)]);
    let c = leaf(&[e("P.b", 2)], &[e("P.c", 3)]);
    for order in [[0, 1, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]] {
        let all = [a.clone(), b.clone(), c.clone()];
        refused("P.a", order.iter().map(|&i| all[i].clone()).collect(), why);
    }
}

/// An assumed declaration that was established with another digest: another value, type or
/// kind gives another unit digest.
#[test]
fn an_assumption_with_another_digest_is_refused() {
    let mut l = three_leaves();
    l[1].assumed[0].digest = [0xee; 32];
    refused("P.t", l, "established with another digest");
    let mut l = three_leaves();
    l[2].assumed[1].digest[31] ^= 1;
    refused("P.t", l, "established with another digest");
}

/// A name established twice: in one list, by two leaves with the same digest or another, by
/// one leaf given twice; and one name of a block against a declaration of that name.
#[test]
fn a_name_established_twice_is_refused() {
    let why = "established twice";
    refused(
        "P.t",
        vec![reporting(&[], &[e("P.t", 5), e("P.t", 5)], 0, 9)],
        why,
    );
    // Two leaves, the same digest: an insertion that tolerated an equal value would pass.
    let mut l = three_leaves();
    l[1].established.push(e("P.f", 1));
    refused("P.t", l, why);
    // Two leaves, another digest: two meanings for one name.
    let mut l = three_leaves();
    l[1].established.push(e("P.f", 8));
    refused("P.t", l, why);
    // One leaf given twice.
    let mut l = three_leaves();
    l.insert(1, l[0].clone());
    refused("P.t", l, why);
    // A block `T` with members `T.mk` and `T.rec` (one entry per name, each with the block's
    // digest), and a definition named `T.mk` or `T.rec` in another leaf, in both orders.
    let block = [e("P.T", 6), e("P.T.mk", 6), e("P.T.rec", 6)];
    for member in ["P.T.mk", "P.T.rec"] {
        let def = [e(member, 7)];
        let t = reporting(&[], &[e("P.t", 5)], 0, 9);
        refused(
            "P.t",
            vec![leaf(&[], &block), leaf(&[], &def), t.clone()],
            why,
        );
        refused("P.t", vec![leaf(&[], &def), leaf(&[], &block), t], why);
    }
    // Two blocks that share one constructor name.
    let other = [e("P.U", 8), e("P.T.mk", 8)];
    refused(
        "P.t",
        vec![
            leaf(&[], &block),
            leaf(&[], &other),
            reporting(&[], &[e("P.t", 5)], 0, 9),
        ],
        why,
    );
}

#[test]
fn a_key_twice_in_an_assumed_list_is_refused() {
    let mut l = three_leaves();
    l[2].assumed.push(e("P.g", 2));
    refused("P.t", l, "twice in a leaf's assumed list");
    // The same key assumed by two leaves is the ordinary case.
    let mut l = three_leaves();
    l[2].assumed.push(e("P.f", 1));
    run("P.t", l).unwrap();
}

#[test]
fn no_leaf_and_a_leaf_that_establishes_nothing_are_refused() {
    refused("P.t", vec![], "no leaf reports the target");
    refused("P.t", vec![leaf(&[], &[])], "establishes nothing");
    // A leaf with an empty established list among honest ones: it could be claimed any number
    // of times, to pad the number of leaves.
    let mut l = three_leaves();
    l.insert(1, leaf(&[e("P.f", 1)], &[]));
    refused("P.t", l, "establishes nothing");
    // A leaf that assumes nothing is the ordinary first leaf.
    run("P.t", vec![reporting(&[], &[e("P.t", 5)], 0, 9)]).unwrap();
}

/// The statement digest is taken from the leaf that established the target, and from no other.
#[test]
fn the_statement_comes_from_the_leaf_that_established_the_target() {
    let why = "no leaf reports the target";
    // Nobody reports.
    let mut l = three_leaves();
    l[2].target = None;
    refused("P.t", l, why);
    // The target is established by no leaf; and only assumed, by a leaf that reports it with
    // the index of another of its entries.
    refused("P.missing", three_leaves(), why);
    let mut l = three_leaves();
    l[2] = reporting(&[e("P.g", 2), e("P.lemma", 3)], &[e("P.aux", 4)], 0, 9);
    refused("P.lemma", l, why);
    // The report points at another entry than the target's, or past the end of the list.
    for index in [0, 2, u32::MAX] {
        let mut l = three_leaves();
        l[2].target.as_mut().unwrap().index = index;
        refused("P.t", l, why);
    }
    // The aggregator's target is another theorem than the reported one: in the same leaf, and
    // in another leaf. The name it would commit is the name whose digest it was given.
    refused("P.aux", three_leaves(), why);
    refused("P.lemma", three_leaves(), why);
    // A report by a leaf that does not hold the target is ignored, whatever its digest.
    let mut l = three_leaves();
    l[1].target = Some(TargetReport {
        index: 0,
        statement_digest: [0x66; 32],
    });
    let got = run("P.t", l.clone()).unwrap();
    assert_eq!(got.statement.statement_digest, [9; 32]);
    // The ignored report is still part of that leaf's record.
    assert_eq!(got.claims[1].record_digest, record_of(&l[1]).digest());
    assert_ne!(
        got.claims[1].record_digest,
        record_of(&three_leaves()[1]).digest()
    );
    // And it is the one that counts when the aggregator's target is that theorem.
    let got = run("P.lemma", l).unwrap();
    assert_eq!(got.statement.statement_digest, [0x66; 32]);
    assert_eq!(got.statement.target, "P.lemma");
}

/// What must not be refused: a leaf nobody needs left out, one definition assumed by several
/// leaves, a leaf with no assumptions in the middle.
#[test]
fn harmless_changes_are_accepted_with_the_same_statement() {
    let want = run("P.t", three_leaves()).unwrap().statement;
    let extra = leaf(&[e("P.f", 1)], &[e("P.unused", 6)]);
    let mut l = three_leaves();
    l.insert(1, extra.clone());
    assert_eq!(run("P.t", l).unwrap().statement, want);
    let mut l = three_leaves();
    l.insert(2, extra);
    l.insert(1, leaf(&[], &[e("P.alone", 7)]));
    l.push(leaf(&[e("P.f", 1), e("P.t", 5)], &[e("P.after", 8)]));
    let got = run("P.t", l).unwrap();
    assert_eq!(got.statement, want);
    assert_eq!(got.claims.len(), 6);
}

/// Names are compared as structured keys, never as printed names.
#[test]
fn names_are_keys_not_printed_names() {
    for (plain, quoted) in [("a.b", "«a.b»"), ("x.1", "x.«1»")] {
        assert_ne!(name_key_of_str(plain), name_key_of_str(quoted));
        // Both established, by two leaves: two different names.
        let t = reporting(&[e(plain, 1)], &[e("P.t", 5)], 0, 9);
        run(
            "P.t",
            vec![leaf(&[], &[e(plain, 1)]), leaf(&[], &[e(quoted, 2)]), t],
        )
        .unwrap();
        // One assumed when only the other was established.
        refused(
            "P.t",
            vec![
                leaf(&[], &[e(plain, 1)]),
                reporting(&[e(quoted, 1)], &[e("P.t", 5)], 0, 9),
            ],
            "no earlier leaf established",
        );
    }
}

/// The lists handed to the aggregator, edited after the leaves ran: every claim is the hash of
/// the record rebuilt from the edited lists, so the edited leaf's claim names no record that a
/// run committed.
#[test]
fn lists_edited_after_the_leaves_ran_match_no_record() {
    let honest = three_leaves();
    let committed: Vec<[u8; 32]> = honest.iter().map(|l| record_of(l).digest()).collect();
    let accepts = |a: &Aggregated| {
        a.claims
            .iter()
            .all(|c| committed.contains(&c.record_digest))
    };
    assert!(accepts(&run("P.t", honest.clone()).unwrap()));

    type Edit = Box<dyn Fn(&mut Vec<AggLeaf>)>;
    let edits: Vec<(&str, Edit)> = vec![
        (
            "an assumed entry dropped",
            Box::new(|l| drop(l[2].assumed.remove(0))),
        ),
        (
            "an assumed entry added",
            Box::new(|l| l[1].assumed.push(e("P.g", 2))),
        ),
        (
            "two assumed entries swapped",
            Box::new(|l| l[2].assumed.swap(0, 1)),
        ),
        (
            "an established entry dropped",
            Box::new(|l| drop(l[0].established.remove(1))),
        ),
        (
            "an established entry added",
            Box::new(|l| l[1].established.push(e("P.more", 6))),
        ),
        (
            "two established entries swapped",
            Box::new(|l| l[0].established.swap(0, 1)),
        ),
        (
            "an entry moved from the assumed to the established list",
            Box::new(|l| {
                let x = l[1].assumed.remove(0);
                l[1].established.push(ListEntry {
                    key: name_key_of_str("P.f2"),
                    ..x
                });
            }),
        ),
        (
            "a key changed",
            Box::new(|l| l[1].established[0] = e("P.lemma2", 3)),
        ),
        ("a salt changed", Box::new(|l| l[1].salt[5] ^= 1)),
        (
            "a report added",
            Box::new(|l| {
                l[0].target = Some(TargetReport {
                    index: 0,
                    statement_digest: [3; 32],
                })
            }),
        ),
        (
            "the statement digest changed",
            Box::new(|l| l[2].target.as_mut().unwrap().statement_digest[0] ^= 1),
        ),
    ];
    let mut reached_the_claims = 0;
    for (what, edit) in edits {
        let mut l = honest.clone();
        edit(&mut l);
        // Some edits are refused by the walk itself; the others give a claim no run backs.
        if let Ok(a) = run("P.t", l) {
            assert!(!accepts(&a), "{what}");
            reached_the_claims += 1;
        }
    }
    assert!(reached_the_claims >= 8, "{reached_the_claims}");
    // A digest changed in an established list and in every later assumption of it: the walk is
    // consistent, and the claims are not the committed records.
    let mut l = honest.clone();
    l[0].established[0].digest = [0x77; 32];
    l[1].assumed[0].digest = [0x77; 32];
    assert!(!accepts(&run("P.t", l).unwrap()));

    // Leaves run under another public root, whitelist or checker committed other records: the
    // aggregator builds every record with its own one context.
    for field in 0..3 {
        let mut r = request("P.t", honest.clone());
        let mut p = programs();
        match field {
            0 => r.public_env_root[0] ^= 1,
            1 => r.axiom_whitelist_digest[0] ^= 1,
            _ => p[0].checker_id[0] ^= 1,
        }
        let a = aggregate(&p, &r).unwrap();
        assert!(
            a.claims
                .iter()
                .all(|c| !committed.contains(&c.record_digest)),
            "field {field}"
        );
    }
    // And a claim names the leaf program of the table, with the id as given.
    let mut p = programs();
    p[0].leaf_id[7] = 9;
    let a = aggregate(&p, &request("P.t", honest)).unwrap();
    assert!(a.claims.iter().all(|c| c.leaf_id == p[0].leaf_id));
}

#[test]
fn the_table_of_leaf_programs_is_checked() {
    let mut r = request("P.t", three_leaves());
    r.checker = 1;
    let e1 = aggregate(&programs(), &r).unwrap_err();
    assert!(e1.to_string().contains("no leaf program"), "{e1}");
    assert!(aggregate(&[], &request("P.t", three_leaves())).is_err());
    // A program id with a word that is not a reduced field element names the same program as
    // its reduced form: refused.
    const ORDER: u32 = 0x7f00_0001;
    assert!(leaf_id_is_canonical(&[ORDER - 1; 8]));
    assert!(leaf_id_is_canonical(&[0; 8]));
    for word in 0..8 {
        for bad in [ORDER, ORDER + 1, u32::MAX] {
            let mut p = programs();
            p[0].leaf_id[word] = bad;
            assert!(!leaf_id_is_canonical(&p[0].leaf_id));
            let err = aggregate(&p, &request("P.t", three_leaves())).unwrap_err();
            assert!(err.to_string().contains("not canonical"), "{err}");
        }
    }
    // A second row is selected by the request, and its checker goes into the statement.
    let two = [
        programs()[0].clone(),
        LeafProgram {
            leaf_id: [9; 8],
            checker_id: [0xbb; 32],
        },
    ];
    let a = aggregate(&two, &r).unwrap();
    assert_eq!(a.statement.checker_id, [0xbb; 32]);
    assert!(a.claims.iter().all(|c| c.leaf_id == [9; 8]));
}

/// What `aggregate` is linear in, counted on a request.
#[test]
fn the_work_of_a_request_is_counted() {
    let r = request("P.t", three_leaves());
    let w = r.work();
    assert_eq!(w.leaves.len(), 3);
    let per_leaf: Vec<(u64, u64)> = w
        .leaves
        .iter()
        .map(|l| (l.assumed, l.established))
        .collect();
    assert_eq!(per_leaf, [(0, 2), (1, 1), (2, 2)]);
    assert_eq!(w.entries(), 8);
    assert_eq!(w.request_bytes, r.encode().len() as u64);
    // Per leaf: two lists, each a tag, a count and its entries (8 + key + 32 each), and the
    // 173-byte record.
    let key = |n: &str| name_key_of_str(n).len() as u64;
    let first = (27 + 8) + (31 + 8) + (8 + key("P.f") + 32) + (8 + key("P.g") + 32) + 173;
    assert_eq!(w.leaves[0].bytes_hashed, first);
    assert_eq!(
        w.bytes_hashed(),
        (27 + 96) + w.leaves.iter().map(|l| l.bytes_hashed).sum::<u64>()
    );
}

/// The decoders: a round trip, and refusal of everything that is not the one encoding.
#[test]
fn the_aggregator_request_has_one_encoding() {
    let r = request("«a.b».c", three_leaves());
    let b = r.encode();
    assert_eq!(decode_agg_request(&b).unwrap(), r);
    let empty = request("", vec![]);
    assert_eq!(decode_agg_request(&empty.encode()).unwrap(), empty);
    for cut in 0..b.len() {
        assert!(decode_agg_request(&b[..cut]).is_err(), "prefix {cut}");
    }
    let mut t = b.clone();
    t.push(0);
    let err = decode_agg_request(&t).unwrap_err();
    assert!(err.to_string().contains("trailing bytes"), "{err}");
    let mut m = b.clone();
    m[3] = 2;
    assert!(decode_agg_request(&m).is_err(), "magic");
    // The last leaf ends in: flag, index, digest, salt.
    let flag = b.len() - 32 - 32 - 4 - 1;
    assert_eq!(b[flag], 1);
    let mut f = b.clone();
    f[flag] = 2;
    assert!(decode_agg_request(&f).is_err(), "flag byte");
    // No report, but an index or a digest in its place.
    let mut none = b.clone();
    none[flag] = 0;
    assert!(decode_agg_request(&none).is_err(), "index and digest");
    none[flag + 1..flag + 5].fill(0);
    assert!(
        decode_agg_request(&none).is_err(),
        "digest without the flag"
    );
    none[flag + 5..flag + 37].fill(0);
    assert!(decode_agg_request(&none).unwrap().leaves[2]
        .target
        .is_none());
    none[flag + 1] = 1;
    assert!(decode_agg_request(&none).is_err(), "index without the flag");
    // A count of leaves past the end of the input.
    let leaves_at = 4 + 1 + 4 + "«a.b».c".len() + 64;
    assert_eq!(b[leaves_at..leaves_at + 4], 3u32.to_le_bytes());
    let mut c = b.clone();
    c[leaves_at..leaves_at + 4].copy_from_slice(&u32::MAX.to_le_bytes());
    let err = decode_agg_request(&c).unwrap_err();
    assert!(err.to_string().contains("count past end"), "{err}");
    // A target that is not UTF-8.
    let mut u = b.clone();
    u[9] = 0xff;
    assert!(decode_agg_request(&u).is_err());
}

#[test]
fn the_leaf_record_has_one_encoding() {
    let with = record_of(&three_leaves()[2]);
    let without = record_of(&three_leaves()[0]);
    for r in [&with, &without] {
        let b = r.encode();
        assert_eq!(&LeafRecord::decode(&b).unwrap(), r);
        for cut in 0..b.len() {
            assert!(LeafRecord::decode(&b[..cut]).is_err());
        }
        let mut t = b.to_vec();
        t.push(0);
        assert!(LeafRecord::decode(&t).is_err());
        let mut m = b;
        m[0] ^= 1;
        assert!(LeafRecord::decode(&m).is_err(), "magic");
        let mut v = b;
        v[4] = 2;
        assert!(LeafRecord::decode(&v).is_err(), "version");
    }
    let mut b = without.encode();
    b[104] = 2;
    assert!(LeafRecord::decode(&b).is_err(), "flag byte");
    b[104] = 0;
    b[105] = 1;
    assert!(LeafRecord::decode(&b).is_err(), "index without the flag");
    b[105] = 0;
    b[140] = 1;
    assert!(LeafRecord::decode(&b).is_err(), "digest without the flag");
}

#[test]
fn the_leaf_witness_has_one_encoding() {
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
    let w = LeafWitness {
        leaf_count: 5,
        public: vec![(vec![1, 0, 0, 0, 1, b'a'], p(0)), (vec![], p(1))],
        assumed: vec![vec![7, 7], vec![], vec![8]],
        established: vec![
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
                    right: None,
                },
            ),
        ],
    };
    let b = encode_leaf_witness(&w);
    assert_eq!(decode_leaf_witness(&b).unwrap(), w);
    assert_eq!(
        decode_leaf_witness(&encode_leaf_witness(&LeafWitness::default())).unwrap(),
        LeafWitness::default()
    );
    for cut in 0..b.len() {
        assert!(decode_leaf_witness(&b[..cut]).is_err(), "prefix {cut}");
    }
    let mut t = b.clone();
    t.push(0);
    let err = decode_leaf_witness(&t).unwrap_err();
    assert!(err.to_string().contains("trailing bytes"), "{err}");
    // The witness of the unsplit guest is another format, and the reverse: each is refused
    // for its magic, also when everything after it would decode.
    let mut unsplit = b.clone();
    unsplit[..4].copy_from_slice(b"PLW\x01");
    let err = decode_leaf_witness(&unsplit).unwrap_err();
    assert!(err.to_string().contains("bad magic"), "{err}");
    let err = pico_lean_statement::decode_witness(&b).unwrap_err();
    assert!(err.to_string().contains("bad magic"), "{err}");
}
