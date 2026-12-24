//! An honest host for the tests: an export cut into leaves with the statement crate's own host
//! functions, the inputs each guest reads, and the native checks the guests are compared with:
//! the functions the guests' `main`s call, each held to the check of the decoded input.

use std::{ops::Range, path::Path};

use pico_lean_statement::{
    aggregate, aggregate_raw, check_export_binary, check_leaf, check_parsed_export_raw_witness,
    check_parsed_leaf_raw_witness, checker_id_split, decode_agg_request, decode_leaf_witness,
    decode_request, decode_witness, guest_input_elements, leaf_input_elements, parse_export_binary,
    pubenv::{
        build_public_env_with, cache::PublicEnv, private_units, prune_for_guest, prune_for_leaf,
        LeafPruned, Pruned,
    },
    AggRequest, Aggregated, AxiomSpec, Claim, EnvLeaf, Error, GuestRequest, LeafChecked,
    LeafProgram, PublicEnvTree, PublicStatement,
};

/// The export of `guest/statement/tests/split/<name>.ndjson`.
pub fn fixture(name: &str) -> Vec<u8> {
    let path = format!(
        "{}/../statement/tests/split/{name}.ndjson",
        env!("CARGO_MANIFEST_DIR")
    );
    std::fs::read(&path).unwrap_or_else(|e| panic!("{path}: {e}"))
}

/// A stand-in public environment for a fixture: every unit of `export` none of whose names
/// has `private` among its components, with the default axioms the export declares admitted.
pub fn library(export: &[u8], private: &str) -> (PublicEnvTree, Vec<AxiomSpec>) {
    let env = build_public_env_with(export, None, false).unwrap();
    let leaves: Vec<EnvLeaf> = env
        .tree
        .leaves()
        .iter()
        .filter(|leaf| !leaf.name.split('.').any(|part| part == private))
        .cloned()
        .collect();
    (PublicEnvTree::new(leaves).unwrap(), env.whitelist)
}

/// Load a public environment by root from a binary CLI cache or a legacy JSON fixture.
pub fn cached_tree(cache: &Path, root: &[u8; 32]) -> PublicEnvTree {
    let digest =
        |hex_digest: &str| -> [u8; 32] { hex::decode(hex_digest).unwrap().try_into().unwrap() };
    for entry in std::fs::read_dir(cache).unwrap_or_else(|e| panic!("{}: {e}", cache.display())) {
        let path = entry.unwrap().path();
        let name = path.file_name().unwrap().to_string_lossy().into_owned();
        if !name.starts_with("env-") {
            continue;
        }
        if name.ends_with(".bin") {
            let env = PublicEnv::decode_bin(&std::fs::read(&path).unwrap()).unwrap();
            if env.root == *root {
                return env.tree().unwrap();
            }
            continue;
        }
        if !name.ends_with(".json") {
            continue;
        }
        let env: serde_json::Value =
            serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
        let leaves: Vec<EnvLeaf> = env["leaves"]
            .as_array()
            .expect("the leaves of a cached environment")
            .iter()
            .map(|leaf| EnvLeaf {
                name: leaf[0].as_str().unwrap().into(),
                key: hex::decode(leaf[1].as_str().unwrap()).unwrap(),
                digest: digest(leaf[2].as_str().unwrap()),
                axioms_ok: leaf[3].as_bool().unwrap(),
            })
            .collect();
        let tree = PublicEnvTree::new(leaves).unwrap();
        if tree.root() == *root {
            return tree;
        }
    }
    panic!(
        "no public environment with the root {} in {}",
        hex::encode(root),
        cache.display()
    )
}

/// Run a native check on a thread with a deep stack, as the guest has. A panic of the checker
/// (a type error) comes back as its message.
pub fn native<T: Send + 'static>(
    check: impl FnOnce() -> Result<T, Error> + Send + 'static,
) -> Result<T, String> {
    std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(check)
        .unwrap()
        .join()
        .map_err(|panic| {
            let message = panic
                .downcast_ref::<String>()
                .cloned()
                .or_else(|| panic.downcast_ref::<&str>().map(|s| s.to_string()));
            format!("panic: {}", message.unwrap_or_default())
        })?
        .map_err(|e| e.to_string())
}

/// A proof to split: the export and witness the single-run guest is given, and the private
/// units in checked order.
pub struct Case {
    pub tree: PublicEnvTree,
    pub request: GuestRequest,
    pub pruned: Pruned,
    /// The names of each private unit.
    pub units: Vec<Vec<String>>,
}

/// The salt of the leaf over a range of units, so that a range has one input in every cut.
pub fn salt_of(units: &Range<usize>) -> [u8; 32] {
    let mut salt = [0x5a; 32];
    salt[..8].copy_from_slice(&(units.start as u64).to_le_bytes());
    salt[8..16].copy_from_slice(&(units.end as u64).to_le_bytes());
    salt
}

impl Case {
    pub fn new(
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
            units: units.into_iter().map(|unit| unit.names).collect(),
        }
    }

    /// A fixture of the statement crate's split tests, with the namespace `Priv` private.
    pub fn fixture(name: &str, target: &str) -> Self {
        let export = fixture(name);
        let (tree, whitelist) = library(&export, "Priv");
        Self::new(&export, tree, whitelist, target)
    }

    /// The proof of a finished `pico-lean prove --execute-only` run: the single-run guest's
    /// request, export and witness as the run left them under `<out>/private/`, and the public
    /// environment of that request from the cache directory the run used.
    pub fn from_cli_run(out: &Path, cache: &Path) -> Self {
        let read = |name: &str| {
            let path = out.join("private").join(name);
            std::fs::read(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
        };
        let request = decode_request(&read("request.bin")).unwrap();
        let tree = cached_tree(cache, &request.public_env_root);
        let pruned = Pruned {
            export: read("guest-export.ndjson"),
            witness: decode_witness(&read("witness.bin")).unwrap(),
        };
        let units = private_units(&pruned.export, &tree).unwrap();
        Self {
            tree,
            request,
            pruned,
            units: units.into_iter().map(|unit| unit.names).collect(),
        }
    }

    /// The index of the private unit that holds `name`.
    pub fn unit_of(&self, name: &str) -> usize {
        self.units
            .iter()
            .position(|unit| unit.iter().any(|n| n == name))
            .unwrap_or_else(|| panic!("no private unit holds {name}"))
    }

    /// The four inputs of the single-run guest.
    pub fn single_input(&self) -> Vec<Vec<u8>> {
        guest_input_elements(
            &[0x5a; 32],
            &self.request,
            &self.pruned.export,
            &self.pruned.witness,
        )
        .unwrap()
    }

    /// The native single-run check.
    pub fn single_native(&self) -> Result<PublicStatement, String> {
        single_check(&self.single_input())
    }

    /// The ranges of units of the leaves for the cuts `cuts`: leaf `i` establishes the units
    /// from `cuts[i - 1]` (0 for the first) up to `cuts[i]`, the last one up to the end.
    pub fn ranges(&self, cuts: &[usize]) -> Vec<Range<usize>> {
        let mut bounds = vec![0];
        bounds.extend_from_slice(cuts);
        bounds.push(self.units.len());
        bounds.windows(2).map(|w| w[0]..w[1]).collect()
    }

    /// The export and witness of the leaf that establishes `units`.
    pub fn leaf(&self, units: &Range<usize>) -> LeafPruned {
        prune_for_leaf(&self.pruned.export, &self.tree, units.clone()).unwrap()
    }

    /// The four inputs of the leaf guest for `leaf`.
    pub fn leaf_input(&self, leaf: &LeafPruned, salt: &[u8; 32]) -> Vec<Vec<u8>> {
        leaf_input_elements(salt, &self.request, &leaf.export, &leaf.witness).unwrap()
    }

    /// The native leaf check.
    pub fn leaf_native(&self, leaf: &LeafPruned, salt: &[u8; 32]) -> Result<LeafChecked, String> {
        leaf_check(&self.leaf_input(leaf, salt))
    }

    /// The aggregator's request for these leaves in this order.
    pub fn agg_request(&self, leaves: &[LeafChecked]) -> AggRequest {
        AggRequest::from_leaves(0, &self.request, leaves)
    }
}

/// The aggregator's table as the aggregator ELF holds it: one row, the leaf program `leaf_id`
/// with this crate's split checker.
pub fn programs(leaf_id: [u32; 8]) -> [LeafProgram; 1] {
    [LeafProgram {
        leaf_id,
        checker_id: checker_id_split(),
    }]
}

/// The native aggregation: the walk the aggregator guest calls, over the request as bytes, and
/// the walk over the decoded request, which must do the same.
pub fn aggregate_native(leaf_id: [u32; 8], request: &AggRequest) -> Result<Aggregated, String> {
    let guest = aggregate_raw(&programs(leaf_id), &request.encode());
    let decoded = aggregate(&programs(leaf_id), request);
    assert_eq!(guest, decoded, "the aggregator guest's walk");
    decoded.map_err(|e| e.to_string())
}

/// Read a guest's salt and request as its `main` does, and run `check` on them, the export and
/// the witness.
fn on_inputs<T: Send + 'static>(
    inputs: &[Vec<u8>],
    check: impl FnOnce(&[u8; 32], &GuestRequest, &[u8], &[u8]) -> Result<T, Error> + Send + 'static,
) -> Result<T, String> {
    let inputs = inputs.to_vec();
    native(move || {
        let [salt, request, export, witness] = &inputs[..] else {
            return Err(Error::Decode("the guest reads four inputs".into()));
        };
        let salt = salt
            .as_slice()
            .try_into()
            .map_err(|_| Error::Decode("salt must be 32 bytes".into()))?;
        check(salt, &decode_request(request)?, export, witness)
    })
}

/// The leaf check on the leaf guest's four inputs: the function its `main` calls, which reads
/// the witness as bytes, and the check of the decoded witness, which also returns the leaf's
/// lists. The two must give the same record or refuse with the same message.
fn leaf_check(inputs: &[Vec<u8>]) -> Result<LeafChecked, String> {
    let guest = on_inputs(inputs, |salt, request, export, witness| {
        let (ef, format) = parse_export_binary(export)?;
        check_parsed_leaf_raw_witness(request, ef, &format, witness.to_vec(), salt)
    });
    let decoded = on_inputs(inputs, |salt, request, export, witness| {
        check_leaf(request, export, &decode_leaf_witness(witness)?, salt)
    });
    let record = decoded.clone().map(|leaf| leaf.record);
    assert_eq!(guest, record, "the leaf guest's check");
    decoded
}

/// The same for the single-run guest: the function its `main` calls, and the check of the
/// decoded witness.
fn single_check(inputs: &[Vec<u8>]) -> Result<PublicStatement, String> {
    let guest = on_inputs(inputs, |_, request, export, witness| {
        let (ef, format) = parse_export_binary(export)?;
        check_parsed_export_raw_witness(request, ef, &format, witness.to_vec())
    });
    let decoded = on_inputs(inputs, |_, request, export, witness| {
        check_export_binary(request, export, &decode_witness(witness)?)
    });
    assert_eq!(guest, decoded, "the single-run guest's check");
    guest
}

/// What the leaf guest's `main` does with its four inputs, natively: the bytes it would commit.
pub fn leaf_main(inputs: &[Vec<u8>]) -> Result<Vec<u8>, String> {
    leaf_check(inputs).map(|leaf| leaf.record.encode().to_vec())
}

/// What the single-run guest's `main` does with its four inputs, natively.
pub fn single_main(inputs: &[Vec<u8>]) -> Result<Vec<u8>, String> {
    single_check(inputs).map(|statement| statement.encode())
}

/// What the aggregator guest's `main` does with its input, natively, for the leaf program
/// `leaf_id`: the claims it would make and the bytes it would commit.
pub fn agg_main(leaf_id: [u32; 8], input: &[u8]) -> Result<(Vec<Claim>, Vec<u8>), String> {
    let guest = aggregate_raw(&programs(leaf_id), input);
    let decoded = decode_agg_request(input).and_then(|r| aggregate(&programs(leaf_id), &r));
    assert_eq!(guest, decoded, "the aggregator guest's walk");
    let aggregated = guest.map_err(|e| e.to_string())?;
    Ok((aggregated.claims, aggregated.statement.encode()))
}
