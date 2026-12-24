//! Shared by the tests of split proofs: the fixtures of `tests/split/`, an honest host that
//! cuts an export into leaves, and runners that turn a panic of the checker into a value.
#![allow(dead_code)]

use std::path::PathBuf;

use pico_lean_statement::{
    aggregate, check_export, check_leaf_with, check_parsed_leaf_raw_witness_with, encode_export,
    encode_leaf_witness, parse_export_binary,
    pubenv::{
        build_public_env_with, private_units, prune_for_guest, prune_for_leaf, LeafPruned, Pruned,
    },
    AggRequest, Aggregated, AxiomSpec, Claim, EnvLeaf, Error, GuestRequest, LeafChecked,
    LeafOptions, LeafProgram, LeafWitness, PublicEnvTree, PublicStatement,
};

/// The table of leaf programs a test aggregator is built with: one row, for the checker of this
/// crate. The id stands for the leaf ELF's, which does not exist in these tests.
pub fn programs() -> [LeafProgram; 1] {
    [LeafProgram {
        leaf_id: [1, 2, 3, 4, 5, 6, 7, 8],
        checker_id: pico_lean_statement::checker_id_split(),
    }]
}

pub fn fixture_path(dir: &str, file: &str) -> PathBuf {
    PathBuf::from(format!("{}/tests/{dir}/{file}", env!("CARGO_MANIFEST_DIR")))
}

/// An export of `tests/split/`.
pub fn fixture(name: &str) -> Vec<u8> {
    let path = fixture_path("split", &format!("{name}.ndjson"));
    std::fs::read(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
}

/// A stand-in public environment for an export: every unit none of whose names has one of the
/// components `private`, with the axioms the export declares among the default ones admitted.
pub fn library(export: &[u8], private: &[&str]) -> (PublicEnvTree, Vec<AxiomSpec>) {
    let env = build_public_env_with(export, None, false).unwrap();
    let leaves: Vec<EnvLeaf> = env
        .tree
        .leaves()
        .iter()
        .filter(|l| !l.name.split('.').any(|c| private.contains(&c)))
        .cloned()
        .collect();
    (PublicEnvTree::new(leaves).unwrap(), env.whitelist)
}

/// What a check did, when it did not return a value.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Refusal {
    /// A rule of the guest refused the input.
    Error(Error),
    /// The checker panicked: a type error, in the guest a failed run.
    Panic(String),
}

impl Refusal {
    pub fn message(&self) -> String {
        match self {
            Refusal::Error(e) => e.to_string(),
            Refusal::Panic(m) => m.clone(),
        }
    }
}

const QUIET: &str = "quiet-check";

/// Run a check on a thread with a deep stack, as the guest has, and wait a minute for it. A
/// panic comes back as its message and is kept off the test output.
pub fn checked<T: Send + 'static>(
    f: impl FnOnce() -> Result<T, Error> + Send + 'static,
) -> Result<T, Refusal> {
    use std::sync::mpsc::{channel, RecvTimeoutError};
    static ONCE: std::sync::Once = std::sync::Once::new();
    ONCE.call_once(|| {
        let previous = std::panic::take_hook();
        std::panic::set_hook(Box::new(move |info| {
            if std::thread::current().name() != Some(QUIET) {
                previous(info);
            }
        }));
    });
    let (tx, rx) = channel();
    let thread = std::thread::Builder::new()
        .name(QUIET.into())
        .stack_size(256 << 20)
        .spawn(move || {
            let _ = tx.send(f());
        })
        .unwrap();
    match rx.recv_timeout(std::time::Duration::from_secs(60)) {
        Ok(r) => r.map_err(Refusal::Error),
        Err(RecvTimeoutError::Timeout) => panic!("the check did not return in 60 s"),
        Err(RecvTimeoutError::Disconnected) => {
            let panic = thread.join().unwrap_err();
            Err(Refusal::Panic(
                panic
                    .downcast_ref::<String>()
                    .cloned()
                    .or_else(|| panic.downcast_ref::<&str>().map(|s| s.to_string()))
                    .unwrap_or_default(),
            ))
        }
    }
}

/// An export with its public environment and request: what the unsplit guest is given, and
/// what a split starts from.
pub struct Case {
    pub tree: PublicEnvTree,
    pub request: GuestRequest,
    /// The guest export and witness of the unsplit check.
    pub pruned: Pruned,
    /// The names of the private units, in checked order.
    pub units: Vec<Vec<String>>,
}

impl Case {
    /// `export` with every unit outside the name components `private` public.
    pub fn new(export: &[u8], private: &[&str], target: &str) -> Self {
        let (tree, whitelist) = library(export, private);
        Self::with_tree(export, tree, whitelist, target)
    }

    pub fn with_tree(
        export: &[u8],
        tree: PublicEnvTree,
        whitelist: Vec<AxiomSpec>,
        target: &str,
    ) -> Self {
        let pruned = prune_for_guest(export, &tree).unwrap();
        let units = private_units(&pruned.export, &tree).unwrap();
        Self {
            request: GuestRequest {
                target: target.into(),
                axiom_whitelist: whitelist,
                public_env_root: tree.root(),
            },
            tree,
            pruned,
            units: units.into_iter().map(|u| u.names).collect(),
        }
    }

    /// The index of the private unit that holds `name`.
    pub fn unit_of(&self, name: &str) -> usize {
        self.units
            .iter()
            .position(|u| u.iter().any(|n| n == name))
            .unwrap_or_else(|| panic!("no private unit holds {name}"))
    }

    /// The unsplit check.
    pub fn unsplit(&self) -> Result<PublicStatement, Refusal> {
        let (req, export, witness) = (
            self.request.clone(),
            self.pruned.export.clone(),
            self.pruned.witness.clone(),
        );
        checked(move || check_export(&req, &export, &witness))
    }

    /// The honest leaf inputs for the cuts `cuts`: leaf `i` establishes the private units from
    /// `cuts[i - 1]` (0 for the first) up to `cuts[i]`, and the last one up to the end.
    pub fn leaves(&self, cuts: &[usize]) -> Vec<LeafPruned> {
        let mut bounds = vec![0];
        bounds.extend_from_slice(cuts);
        bounds.push(self.units.len());
        bounds
            .windows(2)
            .map(|w| prune_for_leaf(&self.pruned.export, &self.tree, w[0]..w[1]).unwrap())
            .collect()
    }

    /// Run one leaf.
    pub fn leaf(&self, leaf: &LeafPruned, salt: u8) -> Result<LeafChecked, Refusal> {
        self.leaf_with(&LeafOptions::default(), leaf, salt)
    }

    /// Run one leaf of a leaf program with other options.
    pub fn leaf_with(
        &self,
        options: &LeafOptions,
        leaf: &LeafPruned,
        salt: u8,
    ) -> Result<LeafChecked, Refusal> {
        run_leaf(options, &self.request, &leaf.export, &leaf.witness, salt)
    }

    /// Cut, run every leaf, and aggregate. `Err` is the first refusal, with the index of the
    /// leaf that refused, or `None` for the aggregator.
    pub fn split(&self, cuts: &[usize]) -> Result<Split, (Option<usize>, Refusal)> {
        self.split_with(&LeafOptions::default(), cuts)
    }

    pub fn split_with(
        &self,
        options: &LeafOptions,
        cuts: &[usize],
    ) -> Result<Split, (Option<usize>, Refusal)> {
        let mut leaves = Vec::new();
        for (i, leaf) in self.leaves(cuts).iter().enumerate() {
            let r = run_leaf(options, &self.request, &leaf.export, &leaf.witness, i as u8);
            leaves.push(r.map_err(|e| (Some(i), e))?);
        }
        let request = AggRequest::from_leaves(0, &self.request, &leaves);
        let aggregated = aggregate(&programs(), &request).map_err(|e| (None, Refusal::Error(e)))?;
        Ok(Split {
            leaves,
            request,
            aggregated,
        })
    }
}

/// A leaf program that leaves a checked theorem a theorem: the option of the shipped leaf
/// turned off, under the identity of this build's checker, so that the test aggregator's table
/// still names it. For what sealing changes, and for the fixtures whose honest proof unfolds
/// the proof of a private theorem, which the shipped leaf refuses.
pub fn unsealed() -> LeafOptions {
    LeafOptions {
        seal_checked_theorems: false,
        ..LeafOptions::default()
    }
}

/// Run the leaf check on an NDJSON export, with the salt `[salt; 32]`: the check of a decoded
/// witness, which also returns the leaf's lists, and beside it the check the leaf guest calls,
/// which reads the witness as bytes. The two must commit the same record, or refuse with the
/// same error or the same panic.
pub fn run_leaf(
    options: &LeafOptions,
    request: &GuestRequest,
    export_ndjson: &[u8],
    witness: &LeafWitness,
    salt: u8,
) -> Result<LeafChecked, Refusal> {
    let export = encode_export(export_ndjson).map_err(Refusal::Error)?;
    let guest = {
        let (options, request, export) = (options.clone(), request.clone(), export.clone());
        let witness = encode_leaf_witness(witness);
        checked(move || {
            let (ef, format) = parse_export_binary(&export)?;
            check_parsed_leaf_raw_witness_with(
                &options,
                &request,
                ef,
                &format,
                witness,
                &[salt; 32],
            )
        })
    };
    let (options, request, witness) = (options.clone(), request.clone(), witness.clone());
    let decoded =
        checked(move || check_leaf_with(&options, &request, &export, &witness, &[salt; 32]));
    assert_eq!(
        guest,
        decoded.clone().map(|leaf| leaf.record),
        "the leaf guest's check against the check of a decoded witness"
    );
    decoded
}

/// An accepted split: the leaves' results, the aggregator's input and its output.
pub struct Split {
    pub leaves: Vec<LeafChecked>,
    pub request: AggRequest,
    pub aggregated: Aggregated,
}

/// The claims a proof system would accept: those naming the test leaf program and a record
/// that one of these leaf runs committed. Pico checks a claim against a real run of the
/// program; here the real runs are the given results of the leaf check.
pub fn oracle_accepts(claims: &[Claim], runs: &[LeafChecked]) -> bool {
    let id = programs()[0].leaf_id;
    claims
        .iter()
        .all(|c| c.leaf_id == id && runs.iter().any(|r| r.record.digest() == c.record_digest))
}

/// An NDJSON export as records, for the edits a dishonest host makes to one.
#[derive(Clone)]
pub struct Records {
    pub lines: Vec<serde_json::Value>,
}

impl Records {
    pub fn parse(export: &[u8]) -> Self {
        let lines = export
            .split(|&b| b == b'\n')
            .filter(|l| !l.is_empty())
            .map(|l| serde_json::from_slice(l).unwrap())
            .collect();
        Self { lines }
    }

    pub fn bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        for l in &self.lines {
            serde_json::to_writer(&mut out, l).unwrap();
            out.push(b'\n');
        }
        out
    }

    /// The id of the name printed as `name` (components joined by dots).
    pub fn name_id(&self, name: &str) -> u64 {
        let mut names = std::collections::HashMap::from([(0u64, String::new())]);
        for l in &self.lines {
            let Some(id) = l.get("in").and_then(|x| x.as_u64()) else {
                continue;
            };
            let (pre, last) = match (l.get("str"), l.get("num")) {
                (Some(s), _) => (
                    s["pre"].as_u64().unwrap(),
                    s["str"].as_str().unwrap().into(),
                ),
                (_, Some(n)) => (n["pre"].as_u64().unwrap(), n["i"].to_string()),
                _ => unreachable!(),
            };
            let full = match names[&pre].as_str() {
                "" => last,
                p => format!("{p}.{last}"),
            };
            if full == name {
                return id;
            }
            names.insert(id, full);
        }
        panic!("the export has no name {name}")
    }

    /// Where `name` is declared: the line, and for a member of an inductive block its list
    /// (`types`, `ctors` or `recs`) and index in it.
    fn place(&self, name: &str) -> (usize, Option<(&'static str, usize)>) {
        let id = self.name_id(name);
        for (i, l) in self.lines.iter().enumerate() {
            for tag in ["axiom", "def", "thm", "opaque", "quot"] {
                if l.get(tag).is_some_and(|b| b["name"] == id) {
                    return (i, None);
                }
            }
            if let Some(block) = l.get("inductive") {
                for list in ["types", "ctors", "recs"] {
                    let members = block[list].as_array().unwrap();
                    if let Some(k) = members.iter().position(|m| m["name"] == id) {
                        return (i, Some((list, k)));
                    }
                }
            }
        }
        panic!("the export does not declare {name}")
    }

    /// The line that declares `name`.
    pub fn line_of(&self, name: &str) -> usize {
        self.place(name).0
    }

    /// The record of `name`: the body of its line, or its entry within an inductive block.
    pub fn decl(&mut self, name: &str) -> &mut serde_json::Value {
        let (i, member) = self.place(name);
        let line = self.lines[i].as_object_mut().unwrap();
        match member {
            Some((list, k)) => &mut line["inductive"][list][k],
            None => line.values_mut().next().unwrap(),
        }
    }

    /// Replace the record of the single declaration `name` by one of another kind.
    pub fn retag(&mut self, name: &str, tag: &str, body: serde_json::Value) {
        let (i, member) = self.place(name);
        assert!(member.is_none());
        self.lines[i] = serde_json::json!({ tag: body });
    }

    /// Drop the line that declares `name`. Uses of the name stay, and refer to nothing.
    pub fn remove(&mut self, name: &str) {
        let i = self.line_of(name);
        self.lines.remove(i);
    }

    /// Give the name `name` another spelling: a single component `to`, as in a kernel name.
    pub fn rename_to_root(&mut self, name: &str, to: &str) {
        let id = self.name_id(name);
        let l = self.lines.iter_mut().find(|l| l["in"] == id).unwrap();
        *l = serde_json::json!({ "in": id, "str": { "pre": 0, "str": to } });
    }
}
