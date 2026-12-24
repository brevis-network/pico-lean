//! Hostile input for the checks the guests call, `check_parsed_export_raw_witness` and
//! `check_parsed_leaf_raw_witness`, which read the witness as bytes: exports that hide a
//! definition from the type checker, two leaves that prove `False` from each other, and
//! witnesses with damaged bytes. [`run_leaf`] runs the leaf guest's check beside the check of a
//! decoded witness and holds the two to each other.
//!
//! The exports of `tests/raw/` are written by hand; the README there says what each one holds.

mod common;

use std::collections::HashSet;

use common::*;
use pico_lean_statement::{
    aggregate, build_leaf_witness, check_export_binary, check_leaf,
    check_parsed_export_raw_witness, check_parsed_leaf_raw_witness, decode_leaf_witness,
    decode_witness, encode_export, encode_leaf_witness, encode_witness, name_key_of_str,
    parse_export_binary, AggRequest, Error, GuestRequest, LeafChecked, LeafOptions, PublicEnvTree,
    PublicWitness,
};

/// The keys of these declarations, with the constructors and the recursor of a type.
fn keys(names: &[&str]) -> HashSet<Vec<u8>> {
    let members = ["", ".rec", ".intro", ".mk", ".a", ".b"];
    names
        .iter()
        .flat_map(|name| members.map(|member| name_key_of_str(&format!("{name}{member}"))))
        .collect()
}

/// A request for `target` under an empty public environment, and that environment.
fn request(target: &str) -> (PublicEnvTree, GuestRequest) {
    let tree = PublicEnvTree::new(vec![]).unwrap();
    let request = GuestRequest {
        target: target.into(),
        axiom_whitelist: vec![],
        public_env_root: tree.root(),
    };
    (tree, request)
}

/// Run one leaf over an export of `tests/raw/` without the records that declare `without`: it
/// assumes `assumed` and establishes the rest.
fn leaf(
    file: &str,
    without: &[&str],
    assumed: &[&str],
    target: &str,
    salt: u8,
) -> Result<LeafChecked, Refusal> {
    let path = fixture_path("raw", &format!("{file}.ndjson"));
    let mut records = Records::parse(&std::fs::read(path).unwrap());
    without.iter().for_each(|name| records.remove(name));
    let export = records.bytes();
    let (tree, request) = request(target);
    let witness = build_leaf_witness(&tree, &export, &keys(assumed)).unwrap();
    run_leaf(&LeafOptions::default(), &request, &export, &witness, salt)
}

/// A leaf may leave out of its export a definition that a declaration it assumes refers to; its
/// checks then take the definition for a constant of unknown value. The type checker refuses
/// each of these three declarations with the definition in the export and without it.
#[test]
fn a_hidden_definition_does_not_hide_a_wrong_declaration() {
    for (file, wrong, definitions, hidden) in [
        // A projection to data out of a structure whose sort is a definition equal to `Prop`.
        ("PropStruct", "P.out", &["P.foo", "P.S"][..], "P.foo"),
        // A constructor with a negative occurrence of its type behind two definitions.
        ("Negative", "P.Bad", &["P.Neg", "P.Neg2"], "P.Neg"),
        // Elimination into every sort from a proposition whose constructor has a field that is
        // data, with the sort of the field behind a definition.
        ("LargeElim", "P.W", &["P.TT", "P.Q"], "P.TT"),
    ] {
        // Everything but the wrong declaration passes: the leaves below assume what is true.
        leaf(file, &[wrong], &[], "P.target", 1)
            .unwrap_or_else(|e| panic!("{file} without {wrong}: {e:?}"));
        let assumed = [&["P.False", "P.True", "P.N", "P.target"], definitions].concat();
        for without in [&[][..], &[hidden]] {
            match leaf(file, without, &assumed, "P.target", 2) {
                Err(Refusal::Panic(_)) => {}
                other => panic!("{file} without {without:?}: {other:?}"),
            }
        }
    }
}

/// Two leaves that prove `False`, each from the theorem the other establishes. Each of them
/// passes: a leaf answers only for what follows from what it assumes. The aggregator refuses
/// them in every order, and lists edited to get past its walk claim a record no leaf committed.
#[test]
fn two_leaves_that_rest_on_each_other_are_not_aggregated() {
    let types = ["P.False", "P.True", "P.N"];
    let run = |file: &str, without: &[&str], assumed: &[&str], salt: u8| {
        leaf(file, without, assumed, "P.t1", salt).unwrap()
    };
    let base = run("Circular1", &["P.t1", "P.t2"], &[], 0);
    let t1 = run("Circular1", &[], &[&types[..], &["P.t2"]].concat(), 1);
    let t2 = run("Circular2", &[], &[&types[..], &["P.t1"]].concat(), 2);
    assert!(t1.record.target.is_some() && t2.record.target.is_none());

    let (_, request) = request("P.t1");
    let honest = |leaves: &[&LeafChecked]| {
        let leaves: Vec<LeafChecked> = leaves.iter().map(|leaf| (*leaf).clone()).collect();
        AggRequest::from_leaves(0, &request, &leaves)
    };
    for leaves in [
        &[&base, &t1, &t2][..],
        &[&base, &t2, &t1],
        &[&base, &t1],
        &[&t1, &base, &t2],
        &[&t1],
        &[&base, &t1, &t2, &t1],
    ] {
        aggregate(&programs(), &honest(leaves)).unwrap_err();
    }

    let runs = [base.clone(), t1.clone(), t2.clone()];
    let of_t2 = |entry: &pico_lean_statement::ListEntry| entry.key == name_key_of_str("P.t2");
    // The assumption of `t2` taken out of the list of the leaf that rests on it.
    let mut edited = honest(&[&base, &t1, &t2]);
    edited.leaves[1].assumed.retain(|entry| !of_t2(entry));
    let aggregated = aggregate(&programs(), &edited).unwrap();
    assert!(!oracle_accepts(&aggregated.claims, &runs));
    // `t2` added to what the first leaf established.
    let mut edited = honest(&[&base, &t1]);
    let entry = t2.established.iter().find(|entry| of_t2(entry)).unwrap();
    edited.leaves[0].established.push(entry.clone());
    let aggregated = aggregate(&programs(), &edited).unwrap();
    assert!(!oracle_accepts(&aggregated.claims, &runs));
}

/// A generator of numbers that are the same in every run (xorshift).
struct Numbers(u64);

impl Numbers {
    fn below(&mut self, end: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 % end as u64) as usize
    }

    /// `bytes` with one to three changes: a bit, a byte, a byte less or more, two bytes
    /// exchanged, or a run of up to 80 bytes copied to another place.
    fn damage(&mut self, bytes: &[u8]) -> Vec<u8> {
        let mut out = bytes.to_vec();
        for _ in 0..1 + self.below(3) {
            let (i, j) = (self.below(out.len()), self.below(out.len()));
            match self.below(6) {
                0 => out[i] ^= 1 << self.below(8),
                1 => out[i] = self.below(256) as u8,
                2 => drop(out.remove(i)),
                3 => out.insert(i, self.below(256) as u8),
                4 => out.swap(i, j),
                _ => {
                    let end = (i + self.below(80)).min(out.len());
                    let run = out[i..end].to_vec();
                    out.splice(j..j, run);
                }
            }
        }
        out
    }
}

/// A check of a binary export and a witness as bytes; returns the bytes to commit.
type Check = fn(&GuestRequest, &[u8], &[u8]) -> Result<Vec<u8>, Error>;

/// The check the single-run guest calls, after its parser.
fn single_guest(request: &GuestRequest, export: &[u8], witness: &[u8]) -> Result<Vec<u8>, Error> {
    let (ef, format) = parse_export_binary(export)?;
    let statement = check_parsed_export_raw_witness(request, ef, &format, witness.to_vec())?;
    Ok(statement.encode())
}

fn single_decoded(request: &GuestRequest, export: &[u8], witness: &[u8]) -> Result<Vec<u8>, Error> {
    let statement = check_export_binary(request, export, &decode_witness(witness)?)?;
    Ok(statement.encode())
}

/// The check the leaf guest calls, after its parser.
fn leaf_guest(request: &GuestRequest, export: &[u8], witness: &[u8]) -> Result<Vec<u8>, Error> {
    let (ef, format) = parse_export_binary(export)?;
    let record = check_parsed_leaf_raw_witness(request, ef, &format, witness.to_vec(), &[5; 32])?;
    Ok(record.encode().to_vec())
}

fn leaf_decoded(request: &GuestRequest, export: &[u8], witness: &[u8]) -> Result<Vec<u8>, Error> {
    let leaf = check_leaf(request, export, &decode_leaf_witness(witness)?, &[5; 32])?;
    Ok(leaf.record.encode().to_vec())
}

fn run(
    check: Check,
    request: &GuestRequest,
    export: &[u8],
    witness: &[u8],
) -> Result<Vec<u8>, Refusal> {
    let (request, export, witness) = (request.clone(), export.to_vec(), witness.to_vec());
    checked(move || check(&request, &export, &witness))
}

fn chain() -> Case {
    Case::new(&fixture("Chain"), &["Priv"], "Priv.target")
}

/// Every entry of the single run's witness is needed and every proof in it is checked: without
/// one of them, or with a bit of its proof changed, the check the guest calls refuses the
/// witness, for the reason the check of the decoded witness gives.
#[test]
fn every_entry_of_the_single_runs_witness_is_checked() {
    let case = chain();
    let export = encode_export(&case.pruned.export).unwrap();
    let honest = &case.pruned.witness;
    let refused = |what: &str, change: &dyn Fn(&mut PublicWitness)| {
        let mut witness = honest.clone();
        change(&mut witness);
        let witness = encode_witness(&witness);
        let guest = run(single_guest, &case.request, &export, &witness);
        let decoded = run(single_decoded, &case.request, &export, &witness);
        assert!(
            matches!(guest, Err(Refusal::Error(Error::Witness(_)))),
            "{what}: {guest:?}"
        );
        assert_eq!(guest, decoded, "{what}");
    };
    for i in 0..honest.public.len() {
        refused(&format!("no public entry {i}"), &|w| {
            w.public.remove(i);
        });
        refused(&format!("the path of public entry {i} changed"), &|w| {
            w.public[i].1.siblings[0][0] ^= 1;
        });
    }
    for i in 0..honest.private.len() {
        refused(&format!("no private entry {i}"), &|w| {
            w.private.remove(i);
        });
        refused(&format!("a neighbour of private entry {i} changed"), &|w| {
            let proof = &mut w.private[i].1;
            let neighbor = proof.left.as_mut().or(proof.right.as_mut());
            neighbor.unwrap().digest[0] ^= 1;
        });
    }
}

/// Give the witness `honest` and 500 damaged copies of it to the check a guest calls and to the
/// check of the decoded witness. Both accept the honest one. On each copy both commit the same
/// bytes, or both refuse, with an error of one kind or with a panic.
fn read_alike(request: &GuestRequest, export: &[u8], honest: &[u8], guest: Check, decoded: Check) {
    let export = encode_export(export).unwrap();
    let both = |witness: &[u8]| {
        (
            run(guest, request, &export, witness),
            run(decoded, request, &export, witness),
        )
    };
    let kind = |refusal: &Refusal| match refusal {
        Refusal::Error(e) => Some(std::mem::discriminant(e)),
        Refusal::Panic(_) => None,
    };
    let (got, want) = both(honest);
    assert_eq!(got.unwrap(), want.unwrap());
    let mut numbers = Numbers(0x9e37_79b9_7f4a_7c15);
    for round in 0..500 {
        match both(&numbers.damage(honest)) {
            (Ok(got), Ok(want)) => assert_eq!(got, want, "round {round}"),
            (Err(got), Err(want)) => {
                assert_eq!(kind(&got), kind(&want), "round {round}: {got:?}, {want:?}")
            }
            (got, want) => panic!("round {round}: the guest's check {got:?}, decoded {want:?}"),
        }
    }
}

#[test]
fn a_damaged_leaf_witness_is_read_as_the_decoded_one() {
    let case = chain();
    for leaf in case.leaves(&[6, 12]) {
        let witness = encode_leaf_witness(&leaf.witness);
        read_alike(
            &case.request,
            &leaf.export,
            &witness,
            leaf_guest,
            leaf_decoded,
        );
    }
}

#[test]
fn a_damaged_witness_of_the_single_run_is_read_as_the_decoded_one() {
    let case = chain();
    let witness = encode_witness(&case.pruned.witness);
    read_alike(
        &case.request,
        &case.pruned.export,
        &witness,
        single_guest,
        single_decoded,
    );
}
