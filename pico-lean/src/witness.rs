//! Test-only faults, so that a negative case reaches the layer it is meant for instead of
//! stopping at the host (the honest split is `pubenv::prune_for_guest` in the statement crate).
//! Three kinds: the input of a guest is corrupted, or cut where the test says; the leaf proofs
//! an aggregator is given are exchanged, replaced or left out; and checks of the host are left
//! out, pico-lean's own and those of Pico's machines, so that a wrong proof reaches the
//! circuits.

/// The faults a test can ask for with `--fault`. Compiled only with the `test-faults` feature.
#[cfg(feature = "test-faults")]
pub mod faults {
    use anyhow::{bail, Context, Result};

    use crate::{
        public::PublicEnv,
        stmt::{
            self, EnvLeaf, GuestRequest, MembershipProof, NeighborProof, NonMembershipProof,
            PublicEnvTree, PublicWitness,
        },
    };

    /// `forge-env:<ndjson>`: a consistent forged public environment, the real leaves plus every
    /// declaration of the given export (claimed axiom-clean). Applied before pruning, so the root,
    /// the paths and the request all agree with it.
    pub fn forge_env(faults: &[String], env: &PublicEnv) -> Result<Option<PublicEnvTree>> {
        let Some(path) = faults.iter().find_map(|f| f.strip_prefix("forge-env:")) else {
            return Ok(None);
        };
        let extra = std::fs::read(path).with_context(|| format!("`{path}`"))?;
        let built = stmt::pubenv::build_public_env_with(&extra, Some(&env.axiom_whitelist), false)
            .map_err(|e| anyhow::anyhow!("forge-env: {e}"))?;
        let mut leaves: Vec<EnvLeaf> = built
            .tree
            .leaves()
            .iter()
            .cloned()
            .map(|mut l| {
                l.axioms_ok = true;
                l
            })
            .collect();
        let forged: std::collections::HashSet<Vec<u8>> =
            leaves.iter().map(|l| l.key.clone()).collect();
        leaves.extend(
            env.leaves
                .iter()
                .filter(|leaf| !forged.contains(&leaf.key))
                .cloned(),
        );
        Ok(Some(
            PublicEnvTree::new(leaves).map_err(|e| anyhow::anyhow!("forge-env: {e}"))?,
        ))
    }

    /// `no-expect:`: the target need not be in the Challenge. `prove` skips the expected statement
    /// and reports what the guest committed (`--execute-only --skip-precheck` only).
    pub fn no_expect(faults: &[String]) -> bool {
        faults.iter().any(|f| f.starts_with("no-expect:"))
    }

    /// `split-at:<p>,<q>,...`: check the proof in several parts, with a new leaf starting at each
    /// of these positions of the private units in checked order, whatever the budgets say.
    pub fn split_at(faults: &[String]) -> Result<Option<Vec<usize>>> {
        let Some(list) = faults.iter().find_map(|f| f.strip_prefix("split-at:")) else {
            return Ok(None);
        };
        list.split(',')
            .filter(|p| !p.is_empty())
            .map(|p| p.parse().with_context(|| format!("split-at: `{p}`")))
            .collect::<Result<Vec<usize>>>()
            .map(Some)
    }

    /// `one-run-rows:<units>`: choose between one run and several parts as if the limit of
    /// global rows of one proof were this many units, so that a small proof takes several
    /// parts by the tool's own choice.
    pub fn one_run_rows(faults: &[String]) -> Result<Option<u64>> {
        let Some(units) = faults.iter().find_map(|f| f.strip_prefix("one-run-rows:")) else {
            return Ok(None);
        };
        let units = units
            .parse()
            .with_context(|| format!("one-run-rows: `{units}`"))?;
        Ok(Some(units))
    }

    /// `leaf-row-limit:<units>`: check and count split leaves against this per-leaf global-row
    /// limit instead of `rows::LIMIT`.
    pub fn leaf_row_limit(faults: &[String]) -> Result<Option<u64>> {
        let Some(units) = faults
            .iter()
            .find_map(|f| f.strip_prefix("leaf-row-limit:"))
        else {
            return Ok(None);
        };
        let units = units
            .parse()
            .with_context(|| format!("leaf-row-limit: `{units}`"))?;
        Ok(Some(units))
    }

    /// `one-run-band:<low>:<high>`: take this band, in units, for the estimate of the global
    /// rows of one run, so that a small proof stands where the estimate cannot tell and its
    /// run is counted.
    pub fn one_run_band(faults: &[String]) -> Result<Option<crate::rows::Estimate>> {
        let Some(band) = faults.iter().find_map(|f| f.strip_prefix("one-run-band:")) else {
            return Ok(None);
        };
        let ends = band
            .split_once(':')
            .and_then(|(low, high)| Some((low.parse().ok()?, high.parse().ok()?)));
        let (low, high) = ends.with_context(|| format!("one-run-band: `{band}`"))?;
        Ok(Some(crate::rows::Estimate { low, high }))
    }

    // `split-whole-reach:` (no argument): give every leaf all the declarations its units reach,
    // not only those its checks look up. Read where the split is set up (`prove.rs`).

    /// `leaf-witness-flip:<p>`: flip a byte of the witness of the leaf that starts at position
    /// `p`, after the host has built it.
    pub fn leaf_witness_flip(faults: &[String]) -> Result<Option<usize>> {
        faults
            .iter()
            .find_map(|f| f.strip_prefix("leaf-witness-flip:"))
            .map(|p| {
                p.parse()
                    .with_context(|| format!("leaf-witness-flip: `{p}`"))
            })
            .transpose()
    }

    /// What is done to the leaf proofs of a split before the aggregator is given them:
    /// `leaf-root:<n>=<file>` gives the file as the proof of leaf `n` (from 1),
    /// `leaf-roots-swap:<n>,<m>` exchanges two, `leaf-root-drop:<n>` leaves one out.
    pub fn leaf_roots(faults: &[String]) -> Result<crate::splitprove::RootFaults> {
        let leaf =
            |n: &str| -> Result<usize> { n.parse().with_context(|| format!("leaf number `{n}`")) };
        let mut out = crate::splitprove::RootFaults::default();
        for fault in faults {
            if let Some(arg) = fault.strip_prefix("leaf-root:") {
                let (n, path) = arg.split_once('=').context("leaf-root:<n>=<file>")?;
                out.replace.push((leaf(n)?, path.into()));
            } else if let Some(arg) = fault.strip_prefix("leaf-roots-swap:") {
                let (n, m) = arg.split_once(',').context("leaf-roots-swap:<n>,<m>")?;
                out.swap = Some((leaf(n)?, leaf(m)?));
            } else if let Some(arg) = fault.strip_prefix("leaf-root-drop:") {
                out.drop = Some(leaf(arg)?);
            }
        }
        Ok(out)
    }

    /// `split-unchecked:own` leaves out pico-lean's own comparison of the aggregator's claims
    /// with the leaf proofs, so that a wrong leaf proof reaches Pico.
    pub fn unchecked(faults: &[String]) -> Result<crate::splitprove::Unchecked> {
        let mut out = crate::splitprove::Unchecked::default();
        for fault in faults {
            match fault.as_str() {
                "split-unchecked:own" => out.own = true,
                other if other.starts_with("split-unchecked:") => {
                    bail!("unknown fault `{other}`: only `split-unchecked:own` exists")
                }
                _ => {}
            }
        }
        Ok(out)
    }

    /// A declaration's structured key, looked up by its display name in `export` (so numeric
    /// components such as `_private.M.0.f` resolve); falls back to the all-string spelling.
    fn key_of(export: &[u8], name: &str) -> Vec<u8> {
        stmt::parse_export(export)
            .ok()
            .and_then(|ef| stmt::canon::Analysis::new(&ef).ok())
            .and_then(|a| {
                let i = a.names.iter().position(|n| n == name)?;
                Some(a.keys[i].clone())
            })
            .unwrap_or_else(|| stmt::name_key_of_str(name))
    }

    /// `force-private:<name>` / `force-public:<name>`: skip the host's pruning and policy checks
    /// and send the whole export, with each declaration classified by the tree except the forced
    /// ones: forced-private gets an empty non-membership proof, forced-public the published
    /// leaf's real membership path. So the guest's own checks are what decide.
    ///
    /// `raw-export:<ndjson>`: the same, but the guest gets that file's records (say, a mutated
    /// copy of `--export`) unpruned and unparsed, only encoded to its binary form record by
    /// record; the witness still comes from `--export`.
    pub fn bypass_prune(
        faults: &[String],
        export: &[u8],
        tree: &PublicEnvTree,
    ) -> Result<Option<(Vec<u8>, PublicWitness)>> {
        let forced = |kind: &str| -> Vec<&str> {
            faults.iter().filter_map(|f| f.strip_prefix(kind)).collect()
        };
        let (fpriv, fpub) = (forced("force-private:"), forced("force-public:"));
        let raw = match forced("raw-export:").as_slice() {
            [] => None,
            [path] => Some(std::fs::read(path).with_context(|| format!("raw-export: `{path}`"))?),
            _ => bail!("raw-export: give it once"),
        };
        if fpriv.is_empty() && fpub.is_empty() && raw.is_none() {
            return Ok(None);
        }
        let ef = stmt::parse_export(export).map_err(|e| anyhow::anyhow!("force-*: {e}"))?;
        let a = stmt::canon::Analysis::new(&ef).map_err(|e| anyhow::anyhow!("force-*: {e}"))?;
        for n in fpriv.iter().chain(&fpub) {
            if !a.names.iter().any(|m| m == n) {
                bail!("force-*: `{n}` is not in the export");
            }
        }
        let mut w = PublicWitness {
            leaf_count: tree.len(),
            ..Default::default()
        };
        for (i, key) in a.keys.iter().enumerate() {
            let name = a.names[i].as_str();
            let public =
                !fpriv.contains(&name) && (fpub.contains(&name) || tree.get(key).is_some());
            if public {
                let p = tree
                    .membership(key)
                    .with_context(|| format!("force-public: `{name}` is not published"))?;
                w.public.push((key.clone(), p));
            } else {
                let empty = NonMembershipProof {
                    left: None,
                    right: None,
                };
                let p = if fpriv.contains(&name) {
                    empty
                } else {
                    tree.non_membership(key).unwrap_or(empty)
                };
                w.private.push((key.clone(), p));
            }
        }
        Ok(Some((raw.unwrap_or_else(|| export.to_vec()), w)))
    }

    fn neighbor(tree: &PublicEnvTree, i: usize) -> NeighborProof {
        let l = &tree.leaves()[i];
        NeighborProof {
            key: l.key.clone(),
            digest: l.digest,
            axioms_ok: l.axioms_ok,
            proof: tree.membership(&l.key).expect("leaf is in the tree"),
        }
    }

    pub fn apply(
        spec: &str,
        export: &[u8],
        tree: &PublicEnvTree,
        req: &mut GuestRequest,
        w: &mut PublicWitness,
    ) -> Result<()> {
        let (kind, arg) = spec.split_once(':').context("--fault takes <kind>:<arg>")?;
        let key = key_of(export, arg);
        let public_pos = |w: &PublicWitness| {
            w.public
                .iter()
                .position(|(k, _)| *k == key)
                .with_context(|| format!("`{arg}` is not a public entry"))
        };
        let private_pos = |w: &PublicWitness| {
            w.private
                .iter()
                .position(|(k, _)| *k == key)
                .with_context(|| format!("`{arg}` is not a private entry"))
        };
        match kind {
            // applied before/instead of pruning, or to the expected statement
            "forge-env" | "force-private" | "force-public" | "raw-export" | "no-expect" => {}
            // applied to the split of the proof into leaves
            "split-at" | "leaf-witness-flip" | "split-whole-reach" | "one-run-rows"
            | "one-run-band" | "leaf-row-limit" => {}
            // applied to the proofs of a split
            "leaf-root" | "leaf-roots-swap" | "leaf-root-drop" | "split-unchecked" => {}
            "env-root" => req.public_env_root = crate::public::decode32(arg)?,
            "whitelist-add" => {
                let mut extra = stmt::axiom_whitelist_from(export, &[arg])?;
                req.axiom_whitelist.append(&mut extra);
            }
            "claim-private" => {
                let i = public_pos(w)?;
                w.public.remove(i);
                w.private.push((
                    key,
                    NonMembershipProof {
                        left: None,
                        right: None,
                    },
                ));
            }
            "claim-public" => {
                let i = private_pos(w)?;
                w.private.remove(i);
                w.public.push((
                    key,
                    MembershipProof {
                        index: 0,
                        siblings: vec![[0; 32]],
                    },
                ));
            }
            "bad-member-path" => {
                let i = public_pos(w)?;
                let p = &mut w.public[i].1;
                match p.siblings.first_mut() {
                    Some(s) => s[0] ^= 1,
                    None => p.index ^= 1,
                }
            }
            "nonmember-gap" => {
                // Two leaves that still bracket the key but are not adjacent.
                let i = private_pos(w)?;
                let pos = match tree.find(&key) {
                    Err(pos) => pos,
                    Ok(_) => bail!("`{arg}` is in the tree"),
                };
                let n = tree.leaves().len();
                let (l, r) = if pos >= 2 && pos < n {
                    (pos - 2, pos)
                } else if pos >= 1 && pos + 1 < n {
                    (pos - 1, pos + 1)
                } else {
                    bail!("no non-adjacent bracket for `{arg}`")
                };
                w.private[i].1 = NonMembershipProof {
                    left: Some(neighbor(tree, l)),
                    right: Some(neighbor(tree, r)),
                };
            }
            "dup-member" => {
                let i = public_pos(w)?;
                let entry = w.public[i].clone();
                w.public.push(entry);
            }
            // The precheck child inherits it (`precheck-hang:`, no argument).
            "precheck-hang" => std::env::set_var(crate::precheck::HANG_VAR, "1"),
            _ => bail!("unknown fault `{kind}`"),
        }
        Ok(())
    }
}
