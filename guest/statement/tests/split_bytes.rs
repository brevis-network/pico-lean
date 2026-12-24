//! The bytes of the split's encodings, held to values computed outside the crate.
//!
//! The leaf and the aggregator share one encoder for each of these, so a field dropped from an
//! encoder is dropped on both sides and every comparison of the two still passes. The constants
//! here are the output of `tests/split/expected_bytes.py`, which writes the layouts from their
//! description with `hashlib` alone.

use pico_lean_statement::{
    aggregate, decode_agg_request, list_digest, name_key_of_str, split_context, AggLeaf,
    AggRequest, LeafProgram, LeafRecord, ListEntry, ListKind, PublicStatement, TargetReport,
    FORMAT_VERSION, LEAF_RECORD_LEN, LEAN_EXPORT_FORMAT,
};

const EMPTY_ASSUMED: &str = "646c08d151d1a0cbe916c54a2a07d25f9e71df6048b85d7b6c577b7d71cb018f";
const EMPTY_ESTABLISHED: &str = "4534517b48da6c18ec5c480464e8f69758d808c7cc8595ebafab3a7050c76e70";
const KEY_A: &str = "0100000004507269760100000002ceb1020000000000000007";
const KEY_B: &str = "0100000004507269760100000006646f75626c65";
const TWO_ASSUMED: &str = "58d71a4f32585f5fce149d795cdb2224ca6fe4cc3c3fbf112b87935b2484223f";
const TWO_ESTABLISHED: &str = "e402fbe4b472078e69f77336f02603e23f43307dc70e3eb98194581709c8a59f";
const CONTEXT: &str = "e03e5e0aacf5880c4fbb2b1feeb8e7e6c927d1837caa1b5ba6af3b62af849a5b";
const RECORD_WITH_TARGET: &str =
    "504c4c4601000000e03e5e0aacf5880c4fbb2b1feeb8e7e6c927d1837caa1b5ba6af3b62af849a5bc85fda73\
     09885808b7009ebb878c3ccddb9f7ce552632ab9f03944a262467dfee402fbe4b472078e69f77336f02603e2\
     3f43307dc70e3eb98194581709c8a59f0101000000b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2\
     b2b2b2b2b2b2b2b2b25a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a";
const RECORD_WITHOUT_TARGET: &str =
    "504c4c4601000000e03e5e0aacf5880c4fbb2b1feeb8e7e6c927d1837caa1b5ba6af3b62af849a5bc85fda73\
     09885808b7009ebb878c3ccddb9f7ce552632ab9f03944a262467dfee402fbe4b472078e69f77336f02603e2\
     3f43307dc70e3eb98194581709c8a59f00000000000000000000000000000000000000000000000000000000\
     0000000000000000005a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a";
const RECORD_DIGEST: &str = "dcd39139b27c5f1bdefaf5970c1cd6ac51c20d72365b8458122fff97134fda1c";
const AGG_REQUEST: &str =
    "504c4101000b000000507269762e646f75626c65c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3\
     c3c3c3c3c3c3c3c3d4d4d4d4d4d4d4d4d4d4d4d4d4d4d4d4d4d4d4d4d4d4d4d4d4d4d4d4d4d4d4d402000000\
     0000000001000000190000000100000004507269760100000002ceb102000000000000000711111111111111\
     1111111111111111111111111111111111111111111111111100000000000000000000000000000000000000\
     0000000000000000000000000000000000000101010101010101010101010101010101010101010101010101\
     01010101010101000000190000000100000004507269760100000002ceb10200000000000000071111111111\
     1111111111111111111111111111111111111111111111111111110200000019000000010000000450726976\
     0100000002ceb102000000000000000711111111111111111111111111111111111111111111111111111111\
     11111111140000000100000004507269760100000006646f75626c6522222222222222222222222222222222\
     222222222222222222222222222222220101000000b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2\
     b2b2b2b2b2b2b2b2b25a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a";
const STATEMENT: &str =
    "01000000a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a105000000332e312e\
     300b000000507269762e646f75626c65b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2\
     b2b2b2b2c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3d4d4d4d4d4d4d4d4\
     d4d4d4d4d4d4d4d4d4d4d4d4d4d4d4d4d4d4d4d4d4d4d4d4";

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn a() -> ListEntry {
    ListEntry {
        key: name_key_of_str("Priv.α.7"),
        digest: [0x11; 32],
    }
}

fn b() -> ListEntry {
    ListEntry {
        key: name_key_of_str("Priv.double"),
        digest: [0x22; 32],
    }
}

const REPORT: TargetReport = TargetReport {
    index: 1,
    statement_digest: [0xb2; 32],
};

#[test]
fn name_keys_are_the_documented_bytes() {
    assert_eq!(hex(&a().key), KEY_A);
    assert_eq!(hex(&b().key), KEY_B);
}

#[test]
fn list_commitments_are_the_documented_bytes() {
    assert_eq!(hex(&list_digest(ListKind::Assumed, &[])), EMPTY_ASSUMED);
    assert_eq!(
        hex(&list_digest(ListKind::Established, &[])),
        EMPTY_ESTABLISHED
    );
    assert_eq!(
        hex(&list_digest(ListKind::Assumed, &[a(), b()])),
        TWO_ASSUMED
    );
    assert_eq!(
        hex(&list_digest(ListKind::Established, &[a(), b()])),
        TWO_ESTABLISHED
    );
}

fn record(target: Option<TargetReport>) -> LeafRecord {
    LeafRecord {
        context: split_context(&[0xa1; 32], &[0xc3; 32], &[0xd4; 32]),
        assumed_commitment: list_digest(ListKind::Assumed, &[a()]),
        established_commitment: list_digest(ListKind::Established, &[a(), b()]),
        target,
        salt: [0x5a; 32],
    }
}

#[test]
fn the_context_and_the_record_are_the_documented_bytes() {
    assert_eq!(hex(&record(None).context), CONTEXT);
    assert_eq!(LEAF_RECORD_LEN, 173);
    assert_eq!(hex(&record(Some(REPORT)).encode()), RECORD_WITH_TARGET);
    assert_eq!(hex(&record(None).encode()), RECORD_WITHOUT_TARGET);
    assert_eq!(hex(&record(Some(REPORT)).digest()), RECORD_DIGEST);
}

fn request() -> AggRequest {
    AggRequest {
        checker: 0,
        target: "Priv.double".into(),
        public_env_root: [0xc3; 32],
        axiom_whitelist_digest: [0xd4; 32],
        leaves: vec![
            AggLeaf {
                assumed: vec![],
                established: vec![a()],
                target: None,
                salt: [0x01; 32],
            },
            AggLeaf {
                assumed: vec![a()],
                established: vec![a(), b()],
                target: Some(REPORT),
                salt: [0x5a; 32],
            },
        ],
    }
}

#[test]
fn the_aggregator_request_is_the_documented_bytes() {
    assert_eq!(hex(&request().encode()), AGG_REQUEST);
    let bytes: Vec<u8> = (0..AGG_REQUEST.len() / 2)
        .map(|i| u8::from_str_radix(&AGG_REQUEST[2 * i..2 * i + 2], 16).unwrap())
        .collect();
    assert_eq!(decode_agg_request(&bytes).unwrap(), request());
}

/// The claim of a leaf is the hash of the documented record, built from the documented context
/// and commitments; and the statement is the documented version-1 layout.
#[test]
fn the_aggregator_claims_and_commits_the_documented_bytes() {
    let programs = [LeafProgram {
        leaf_id: [8, 7, 6, 5, 4, 3, 2, 1],
        checker_id: [0xa1; 32],
    }];
    // The second leaf alone: it assumes nothing, so that the walk accepts it.
    let mut request = request();
    request.leaves.remove(0);
    request.leaves[0].assumed.clear();
    let mut expected = record(Some(REPORT));
    expected.assumed_commitment = list_digest(ListKind::Assumed, &[]);
    let got = aggregate(&programs, &request).unwrap();
    assert_eq!(got.claims.len(), 1);
    assert_eq!(got.claims[0].leaf_id, [8, 7, 6, 5, 4, 3, 2, 1]);
    assert_eq!(got.claims[0].record_digest, expected.digest());
    assert_eq!(hex(&got.statement.encode()), STATEMENT);
    assert_eq!(
        got.statement,
        PublicStatement {
            format_version: FORMAT_VERSION,
            checker_id: [0xa1; 32],
            lean_export_format: LEAN_EXPORT_FORMAT.into(),
            target: "Priv.double".into(),
            statement_digest: [0xb2; 32],
            public_env_root: [0xc3; 32],
            axiom_whitelist_digest: [0xd4; 32],
        }
    );
}

/// The list encoding is injective where it could fail to be: bytes moved between a key and its
/// neighbour, an entry split in two, and one list under the two tags.
#[test]
fn lists_that_differ_have_different_commitments() {
    let e = |key: &[u8], d: u8| ListEntry {
        key: key.to_vec(),
        digest: [d; 32],
    };
    let digest = |l: &[ListEntry]| list_digest(ListKind::Established, l);
    // A byte moved from the end of one key to the start of the next.
    assert_ne!(
        digest(&[e(b"ab", 1), e(b"c", 2)]),
        digest(&[e(b"a", 1), e(b"bc", 2)])
    );
    // One entry whose key holds what would be a second entry's bytes.
    let mut joined = b"a".to_vec();
    joined.extend_from_slice(&[1; 32]);
    joined.extend_from_slice(&1u64.to_le_bytes());
    joined.extend_from_slice(b"b");
    assert_ne!(digest(&[e(b"a", 1), e(b"b", 2)]), digest(&[e(&joined, 2)]));
    // A list and its prefix; an empty key; the order of two entries.
    assert_ne!(digest(&[e(b"a", 1)]), digest(&[e(b"a", 1), e(b"", 0)]));
    assert_ne!(digest(&[]), digest(&[e(b"", 0)]));
    assert_ne!(
        digest(&[e(b"a", 1), e(b"b", 2)]),
        digest(&[e(b"b", 2), e(b"a", 1)])
    );
    // The two kinds never agree, on any list.
    for l in [vec![], vec![e(b"a", 1)], vec![e(b"a", 1), e(b"b", 2)]] {
        assert_ne!(
            list_digest(ListKind::Assumed, &l),
            list_digest(ListKind::Established, &l)
        );
    }
}

/// The context changes with each of its three inputs, and the record with each of its fields.
#[test]
fn every_field_reaches_the_context_and_the_record() {
    let base = split_context(&[1; 32], &[2; 32], &[3; 32]);
    assert_ne!(base, split_context(&[9; 32], &[2; 32], &[3; 32]));
    assert_ne!(base, split_context(&[1; 32], &[9; 32], &[3; 32]));
    assert_ne!(base, split_context(&[1; 32], &[2; 32], &[9; 32]));
    // Two inputs swapped.
    assert_ne!(base, split_context(&[2; 32], &[1; 32], &[3; 32]));

    let r = record(Some(REPORT));
    let mut others = Vec::new();
    for f in 0..7 {
        let mut o = r.clone();
        match f {
            0 => o.context[0] ^= 1,
            1 => o.assumed_commitment[0] ^= 1,
            2 => o.established_commitment[0] ^= 1,
            3 => o.target = None,
            4 => o.target.as_mut().unwrap().index ^= 1,
            5 => o.target.as_mut().unwrap().statement_digest[0] ^= 1,
            _ => o.salt[0] ^= 1,
        }
        assert_ne!(o.digest(), r.digest(), "field {f}");
        assert_eq!(LeafRecord::decode(&o.encode()).unwrap(), o);
        others.push(o.encode());
    }
    others.sort();
    others.dedup();
    assert_eq!(others.len(), 7);
}
