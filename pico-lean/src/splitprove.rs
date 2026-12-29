//! Where the proofs of a split are made: one proof per leaf, then the aggregator's over them.
//!
//! [`prove_leaf`] takes a leaf's input to its complete combine root with Pico's SDK and returns
//! the root as the SDK exports it. [`prove_aggregator`] takes the aggregator's input and the
//! leaves' roots and returns the COMPRESS proof of the aggregator, whose tree holds one deferred
//! node per leaf root.
//!
//! Around them, [`prove_leaves`] proves the leaves of a checked split from the inputs stored
//! under `private/split/` and keeps each leaf's root in the leaf's directory, and [`aggregate`]
//! reads those files back, holds what the aggregator will claim against them, and proves the
//! aggregator. The two are separate steps on purpose: leaves can be proved one at a time, in any
//! order and in several invocations, and the aggregator later from the files.
//!
//! The leaf and the aggregator are the programs embedded in this binary. No program id is
//! written here: each is computed from its ELF.

use std::{
    num::NonZeroUsize,
    path::{Path, PathBuf},
    sync::OnceLock,
    time::Instant,
};

use anyhow::{anyhow, ensure, Context, Result};
use pico_mle_core::p3_field::{PrimeCharacteristicRing, PrimeField32};
use pico_prover::{ClaimMismatch, Phase, ProveError, Prover, Stdin};
use pico_verifier::{
    envelope::decode_root_proof_v3,
    public_values::{committed_value_digest, recursion_public_values},
};
use pico_vm::{
    emulator::{
        recursion::public_values::RECURSION_PUBLIC_VALUES_COL_MAP,
        riscv::record::{get_prover_hardware_config, GpuMemoryTier},
    },
    mle::machine::{
        convert::ProofWithVk,
        exe::RiscvVmVk,
        recursion::Kb,
        vk_bundle::{encode_vk_bundle_v3, riscv_vm_vk_for_elf},
        vk_map::MleVkMap,
    },
    primitives::consts::DIGEST_SIZE,
};

use crate::{
    advice::of_the_prover,
    leaf,
    prove::{caught, Fresh},
    rows,
    safety::{self, Terminal},
    split::Checked,
    stmt::{self, Claim, LeafProgram},
    vkey::Program,
    wrap,
};

/// One leaf's proof: its complete combine root with the key it verifies under, as the
/// envelope Pico's SDK exports for a root (`Proof::export_v3`), and the bytes the run committed.
pub struct LeafProof {
    pub root_envelope: Vec<u8>,
    pub committed: Vec<u8>,
    pub chunk_proofs: Option<usize>,
}

/// The proof of a split: the aggregator's fresh proof, the bundle that names the aggregator's
/// program id, and the bytes the aggregator committed. What `public/` is written from, as for
/// an unsplit proof.
pub struct AggregatorProof {
    pub fresh: Fresh,
    pub vk_bundle: Vec<u8>,
    pub committed: Vec<u8>,
}

/// How the proofs of a split are made: the settings of an unsplit proof.
#[derive(Clone, Copy, Debug)]
pub struct Settings {
    /// log2 of the instructions per chunk.
    pub chunk_log2: u8,
    /// Chunk and recursion proofs in flight at once; `None` is Pico's own default.
    pub concurrency: Option<NonZeroUsize>,
    pub emulation_workers: Option<NonZeroUsize>,
    /// Prove a leaf whose global rows were never counted: its directory holds no count. Off:
    /// such a leaf is not proved. A count that is there decides whatever this says: one taken
    /// on another input or at another chunk size, or one over the limit of one proof, stops
    /// the leaf.
    pub uncounted: bool,
    /// Testing: host-side checks left out. All off in a build without the `test-faults`
    /// feature.
    pub unchecked: Unchecked,
}

/// The file of a leaf's directory that holds its proof: the root envelope. Private, as the
/// leaf's input is: it is a proof about a part of the private Lean proof, and with the leaf's
/// record it confirms a guess of that part.
pub const ROOT: &str = "root.v3";
/// Time and peak memory of every stage, under `private/split/`: one block per invocation.
pub const STAGES: &str = "stages.tsv";
const AGG_LOG: &str = "agg-prove.log";
/// What the child that learns the cards' memory tier writes, under `private/split/`.
const TIER_LOG: &str = "card-tier.log";
const LEAF_LOG: &str = "prove.log";
const AGG_REFUSED_LOG: &str = "agg-refused.log";

/// The identity of an embedded guest program, computed from its ELF, once per process: it
/// commits the program's tables, which takes seconds.
fn vm_vk(program: Program) -> Result<RiscvVmVk> {
    static LEAF: OnceLock<RiscvVmVk> = OnceLock::new();
    static AGG: OnceLock<RiscvVmVk> = OnceLock::new();
    let cell = match program {
        Program::Leaf => &LEAF,
        Program::Agg => &AGG,
        Program::Single => {
            return riscv_vm_vk_for_elf(program.embedded_elf()?).map_err(anyhow::Error::msg)
        }
    };
    if let Some(vk) = cell.get() {
        return Ok(vk.clone());
    }
    let vk = riscv_vm_vk_for_elf(program.embedded_elf()?).map_err(anyhow::Error::msg)?;
    Ok(cell.get_or_init(|| vk).clone())
}

fn id_words(vk: &RiscvVmVk) -> [u32; 8] {
    vk.digest().map(|word| word.as_canonical_u32())
}

fn id_hex(id: &[u32; 8]) -> String {
    let words: String = id.iter().map(|word| format!("{word:08x}")).collect();
    format!("0x{words}")
}

/// What a leaf root's public values say of the run it proves: what the aggregator's claim of
/// it is held to.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RootFacts {
    /// The program's id, as eight words.
    pub program: [u32; 8],
    /// SHA-256 of the bytes the run committed.
    pub committed_digest: [u8; 32],
    /// The digest of the proofs the run itself claimed: zero when it claimed none.
    pub deferred_digest: [u32; 8],
    pub vk_root: [u32; 8],
    pub complete: bool,
}

/// Read [`RootFacts`] from a root. Nothing is verified here.
pub fn root_facts(root: &ProofWithVk) -> Result<RootFacts> {
    let col = RECURSION_PUBLIC_VALUES_COL_MAP;
    let pvs = recursion_public_values(&root.0.public_values).map_err(|e| anyhow!("{e}"))?;
    let words = |idx: &[usize; DIGEST_SIZE]| idx.map(|i| pvs[i].as_canonical_u32());
    Ok(RootFacts {
        program: words(&col.riscv_vk_digest),
        committed_digest: committed_value_digest(pvs).map_err(|e| anyhow!("{e}"))?,
        deferred_digest: words(&col.deferred_proofs_digest),
        vk_root: words(&col.vk_root),
        complete: pvs[col.flag_complete] == Kb::ONE,
    })
}

/// The whitelist this build proves and verifies under. Loaded once per process.
pub fn shipped_map() -> Result<std::sync::Arc<MleVkMap>> {
    static MAP: OnceLock<std::sync::Arc<MleVkMap>> = OnceLock::new();
    if let Some(map) = MAP.get() {
        return Ok(std::sync::Arc::clone(map));
    }
    let map = MleVkMap::shipped().map_err(|e| anyhow!("the shipped whitelist: {e}"))?;
    ensure!(
        map.root() == pico_verifier::shipped_vk_root(),
        "the prover's and the verifier's whitelist roots differ"
    );
    Ok(std::sync::Arc::clone(
        MAP.get_or_init(|| std::sync::Arc::new(map)),
    ))
}

/// Testing: this tool's own comparison of the aggregator's claims with the leaf proofs left
/// out, so that a wrong leaf proof reaches Pico, which has to refuse it. Off outside the
/// negative tests.
#[derive(Clone, Copy, Debug, Default)]
pub struct Unchecked {
    pub own: bool,
}

/// The bundle a leaf root verifies under: the leaf program's identity and the shipped
/// whitelist. Made from the embedded leaf ELF, never read from a file beside a proof.
fn leaf_bundle() -> Result<Vec<u8>> {
    encode_vk_bundle_v3(&vm_vk(Program::Leaf)?, &*shipped_map()?).map_err(anyhow::Error::msg)
}

/// The leaf program ready to prove: its keys are made once for all leaves of an invocation.
pub struct LeafProver {
    prover: Prover,
    bundle: Vec<u8>,
}

impl LeafProver {
    pub fn new(settings: &Settings) -> Result<Self> {
        let elf = Program::Leaf.embedded_elf()?;
        // Whitelist mode, as for an unsplit proof: only its roots can sit under a deferred node
        // of a whitelist-mode tree.
        let mut builder = Prover::builder(elf)
            .shipped_whitelist()
            .chunk_size(1 << settings.chunk_log2);
        if let Some(n) = settings.concurrency {
            builder = builder.concurrency(n);
        }
        if let Some(n) = settings.emulation_workers {
            builder = builder.emulation_workers(n);
        }
        let prover = caught(|| builder.build()).context("the leaf program could not be set up")?;
        ensure!(
            prover.program_id().as_words() == id_words(&vm_vk(Program::Leaf)?),
            "the prover and `pico-lean vkey --program leaf` disagree on the leaf's program id"
        );
        let bundle = leaf_bundle()?;
        ensure!(
            bundle == prover.vk_bundle()?,
            "the prover's bundle for the leaf program is not the one made from its ELF"
        );
        Ok(Self { prover, bundle })
    }
}

/// Prove one leaf: the leaf guest on the four vectors of `input` (salt, request, export,
/// witness, in that order on its stdin), in whitelist mode, to its complete combine root.
pub fn prove_leaf(prover: &mut LeafProver, input: [&[u8]; 4]) -> Result<LeafProof> {
    let mut stdin = Stdin::new();
    for element in input {
        stdin.write_bytes(element);
    }
    // `Prover::prove` ends at the complete combine root, verified, with the committed bytes
    // bound to it. On a `cuda` build it runs on the GPU pipeline.
    let proof = prover
        .prover
        .prove(stdin)
        .map_err(|e| anyhow!("the leaf guest rejected its input or proving failed: {e}"))?;
    ensure!(
        proof.binds_complete_execution(),
        "the leaf's proof does not bind a complete execution"
    );
    let (root_envelope, committed) = proof.export_v3()?;
    // What another process will be given: the envelope's bytes, through the standalone verifier.
    pico_verifier::verify(&prover.bundle, &root_envelope, &committed)
        .map_err(|e| anyhow!("the leaf's fresh proof does not verify: {e}"))?;
    Ok(LeafProof {
        root_envelope,
        committed,
        chunk_proofs: proof.chunk_count(),
    })
}

/// Why the leaf proofs given are not the ones the aggregator will claim. `leaf` counts from 0.
#[derive(Debug)]
pub struct LeafMismatch {
    pub leaf: Option<usize>,
    pub why: String,
}

/// The claims the aggregator guest will make on `request`, from its own function run natively
/// with the embedded leaf program's id: `(leaf program id, SHA-256 of the leaf's record)` per
/// leaf, and the statement it will commit.
fn native_claims(request: &[u8]) -> Result<stmt::Aggregated> {
    let request = stmt::decode_agg_request(request)?;
    let programs = [LeafProgram {
        leaf_id: id_words(&vm_vk(Program::Leaf)?),
        checker_id: stmt::checker_id_split(),
    }];
    stmt::aggregate(&programs, &request).map_err(|e| {
        anyhow::Error::new(RefusedInput {
            detail: e.to_string(),
        })
    })
}

/// The aggregator's function refused its input. Its own words can quote that input, which is
/// private, so they are kept apart from the sentence for the terminal.
#[derive(Debug)]
struct RefusedInput {
    detail: String,
}

impl std::fmt::Display for RefusedInput {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "the aggregator refuses its input")
    }
}

impl std::error::Error for RefusedInput {}

/// For an error that is the aggregator's refusal: its reason written to `log`, a private file,
/// and the file named. Any other error comes back as it is.
fn reason_in_private_log(e: anyhow::Error, log: &Path) -> anyhow::Error {
    let Some(refused) = e.downcast_ref::<RefusedInput>() else {
        return e;
    };
    match std::fs::write(log, format!("{}\n", refused.detail)) {
        Ok(()) => anyhow!("{refused}: the reason is in {} (private)", log.display()),
        Err(_) => e,
    }
}

/// Hold the leaf proofs to what the aggregator will claim, before anything is proved: per leaf,
/// in order, the proof is a complete run of the leaf program that claimed nothing itself, it
/// committed the record whose SHA-256 the aggregator claims, and it verifies under the leaf
/// program's identity and the shipped whitelist. Milliseconds per leaf.
///
/// Pico's SDK refuses each of these too, before anything is proved ([`explain`]). This
/// comparison comes first because it needs no prover: it answers before the aggregator's keys
/// are made, and names the leaf's file.
pub fn check_leaf_roots(claims: &[Claim], roots: &[ProofWithVk]) -> Result<(), LeafMismatch> {
    use rayon::prelude::*;

    let general = |why: String| LeafMismatch { leaf: None, why };
    if claims.len() != roots.len() {
        return Err(general(format!(
            "the aggregator claims {} leaf proof(s) and {} are given",
            claims.len(),
            roots.len()
        )));
    }
    let apex = leaf_bundle()
        .and_then(|bundle| {
            let bundle = pico_verifier::bundle::decode_vk_bundle_v3(&bundle)?;
            Ok(pico_verifier::bundle::apex_from_bundle(
                &bundle,
                pico_verifier::shipped_vk_root(),
            )?)
        })
        .map_err(|e| general(format!("the leaf program's verifier: {e:#}")))?;
    let shipped_root = pico_verifier::shipped_vk_root().map(|word| word.as_canonical_u32());
    let verdicts: Vec<Result<(), LeafMismatch>> = claims
        .par_iter()
        .zip(roots)
        .enumerate()
        .map(|(i, (claim, root))| {
            let refuse = |why: String| LeafMismatch { leaf: Some(i), why };
            let facts: RootFacts =
                root_facts(root).map_err(|e| refuse(format!("not a root proof: {e:#}")))?;
            if facts.program != claim.leaf_id {
                return Err(refuse(format!(
                    "it is a proof of another program ({}), not of the leaf program ({})",
                    id_hex(&facts.program),
                    id_hex(&claim.leaf_id)
                )));
            }
            if facts.committed_digest != claim.record_digest {
                let why = match claims
                    .iter()
                    .position(|other| other.record_digest == facts.committed_digest)
                {
                    Some(j) => format!(
                        "it is the proof of leaf {}: the leaf proofs are in another order than the \
                         aggregator claims them",
                        j + 1
                    ),
                    None => format!(
                        "it committed another record (SHA-256 {}) than the aggregator claims for \
                         this leaf ({}): it is from another run, of another proof or under another \
                         public environment",
                        hex::encode(facts.committed_digest),
                        hex::encode(claim.record_digest)
                    ),
                };
                return Err(refuse(why));
            }
            if !facts.complete {
                return Err(refuse("it is not the proof of a complete run".into()));
            }
            if facts.deferred_digest != [0; 8] {
                return Err(refuse(
                    "its run claimed other proofs itself, which a leaf never does".into(),
                ));
            }
            if facts.vk_root != shipped_root {
                return Err(refuse(
                    "it was proved under another whitelist than this build's".into(),
                ));
            }
            apex.verify(root)
                .map_err(|e| refuse(format!("it does not verify: {e}")))?;
            Ok(())
        })
        .collect();
    for verdict in verdicts {
        verdict?;
    }
    Ok(())
}

fn decode_roots(leaf_roots: &[Vec<u8>]) -> Result<Vec<ProofWithVk>, LeafMismatch> {
    use rayon::prelude::*;

    let decoded: Vec<Result<ProofWithVk, LeafMismatch>> = leaf_roots
        .par_iter()
        .enumerate()
        .map(|(i, envelope)| {
            decode_root_proof_v3(envelope).map_err(|e| LeafMismatch {
                leaf: Some(i),
                why: format!("it does not decode as a root proof: {e}"),
            })
        })
        .collect();
    decoded.into_iter().collect()
}

// The stages of the aggregator's proof, as they are named on the terminal.
pub const KEYGEN: &str = "keygen";
pub const SUB_PROOFS: &str = "leaf proofs taken as sub-proofs";
pub const PROVE: &str = "prove";

/// The aggregator program ready to prove, in whitelist mode as the leaves are.
fn aggregator_prover(settings: &Settings) -> Result<Prover> {
    let mut builder = Prover::builder(Program::Agg.embedded_elf()?)
        .shipped_whitelist()
        .chunk_size(1 << settings.chunk_log2);
    if let Some(n) = settings.concurrency {
        builder = builder.concurrency(n);
    }
    if let Some(n) = settings.emulation_workers {
        builder = builder.emulation_workers(n);
    }
    let prover = builder
        .build()
        .map_err(|e| anyhow!("the aggregator program could not be set up: {e}"))?;
    ensure!(
        prover.program_id().as_words() == id_words(&vm_vk(Program::Agg)?),
        "the prover and `pico-lean vkey --program agg` disagree on the aggregator's program id"
    );
    Ok(prover)
}

/// Pico's refusal of the aggregator's run in this tool's terms: which leaf, counted from 1.
/// The SDK counts claims and sub-proofs from 0, the claims in the order of the request's leaves.
fn explain(e: ProveError) -> anyhow::Error {
    match e {
        ProveError::SubProofRefused { index, reason } => anyhow!(
            "Pico does not take the proof given for leaf {} as a sub-proof: {reason}",
            index + 1
        ),
        ProveError::ClaimsMismatch { reason } => match reason {
            ClaimMismatch::MissingSubProof {
                claims,
                sub_proofs,
                index,
                ..
            } => anyhow!(
                "the aggregator claims {claims} leaf proof(s) and {sub_proofs} are given: none \
                 of them is the proof of leaf {}",
                index + 1
            ),
            ClaimMismatch::ExtraSubProof {
                claims,
                sub_proofs,
                index,
            } => anyhow!(
                "the aggregator claims {claims} leaf proof(s) and {sub_proofs} are given: the \
                 one in place {} is the proof of no leaf it claims",
                index + 1
            ),
            ClaimMismatch::WrongOrder { index } => anyhow!(
                "the leaf proofs are in another order than the aggregator claims them: the \
                 proof given for leaf {} is the first out of place",
                index + 1
            ),
            ClaimMismatch::AnotherProgram {
                claim, sub_proof, ..
            } => anyhow!(
                "the proof given for leaf {} is a proof of another program than the leaf \
                 program, which the aggregator claims for leaf {}",
                sub_proof + 1,
                claim + 1
            ),
            ClaimMismatch::AnotherOutput {
                claim, sub_proof, ..
            } => anyhow!(
                "the proof given for leaf {} committed another record than the aggregator \
                 claims for leaf {}",
                sub_proof + 1,
                claim + 1
            ),
            other => anyhow!("the aggregator's claims are not the leaf proofs given: {other}"),
        },
        ProveError::SubProofsMissing { .. } => {
            anyhow!("the aggregator claims leaf proofs and none was given")
        }
        other => anyhow!("the aggregator guest rejected its input or proving failed: {other}"),
    }
}

/// Prove the aggregator: the aggregator guest on `request` (its one input vector), claiming the
/// leaves' proofs, to COMPRESS, or with `wrap` to the bundle gnark wraps. `leaf_roots` are the
/// leaves' root envelopes in the order of the request's leaves, and `records` the bytes each
/// leaf's run committed, in the same order.
///
/// Pico's SDK proves a run together with the proofs its guest claims. Each stored root is first
/// made a sub-proof: verified under the shipped whitelist, whatever program it is of, and bound
/// to its leaf's record by hash. The SDK then runs the guest and refuses, before anything is
/// proved, claims that are not the sub-proofs given. This file's own comparison
/// ([`check_leaf_roots`]) stays in front of both: it needs no prover, so it refuses in
/// milliseconds, and it names the leaf and the reason in this tool's words.
///
/// `stage` is told each stage as it starts.
#[cfg(test)]
pub fn prove_aggregator(
    settings: &Settings,
    request: &[u8],
    leaf_roots: &[Vec<u8>],
    records: &[Vec<u8>],
    wrap: Option<wrap::System>,
    stage: &mut dyn FnMut(&'static str, String),
) -> Result<AggregatorProof> {
    prove_aggregator_inner(settings, request, leaf_roots, records, wrap, true, stage)
}

fn prove_aggregator_inner(
    settings: &Settings,
    request: &[u8],
    leaf_roots: &[Vec<u8>],
    records: &[Vec<u8>],
    wrap: Option<wrap::System>,
    verify_claims: bool,
    stage: &mut dyn FnMut(&'static str, String),
) -> Result<AggregatorProof> {
    use rayon::prelude::*;

    let aggregated = native_claims(request)?;
    if verify_claims && !settings.unchecked.own {
        let named = |m: LeafMismatch| match m.leaf {
            Some(i) => anyhow!("the proof given for leaf {}: {}", i + 1, m.why),
            None => anyhow!("{}", m.why),
        };
        let roots = decode_roots(leaf_roots).map_err(named)?;
        check_leaf_roots(&aggregated.claims, &roots).map_err(named)?;
    }

    stage(KEYGEN, String::new());
    let mut prover = aggregator_prover(settings)?;
    stage(SUB_PROOFS, format!("{} leaf proof(s)", leaf_roots.len()));
    let verified: Vec<Result<_>> = leaf_roots
        .par_iter()
        .enumerate()
        .map(|(i, envelope)| {
            // The record of the leaf whose place the proof is given in: a proof of another record
            // is not bound to it.
            let record = records.get(i).cloned().unwrap_or_default();
            prover.verify_sub_proof_v3(envelope, record).map_err(|e| {
                anyhow!(
                    "the proof given for leaf {} is not a proof of that leaf's record under this \
                     build's whitelist: {e}",
                    i + 1
                )
            })
        })
        .collect();
    let mut sub_proofs = Vec::with_capacity(leaf_roots.len());
    for res in verified {
        sub_proofs.push(res?);
    }

    let to = match wrap {
        Some(wrap) => format!("to the bundle of the {} wrap", wrap.name()),
        None => String::new(),
    };
    stage(PROVE, to);
    let mut stdin = Stdin::new();
    stdin.write_bytes(request);
    // Both entry points take the same sub-proofs and refuse them for the same reasons at the
    // same points. The wrap's is the one a single run's wrap goes through, with no sub-proofs.
    let (fresh, committed) = match wrap {
        Some(wrap) => {
            let bundle = prover
                .prove_evm_with_sub_proofs(stdin, &sub_proofs)
                .map_err(explain)?;
            let committed = bundle.proof().committed().as_bytes().to_vec();
            (Fresh::Wrapped(Box::new(bundle), wrap), committed)
        }
        None => {
            let proof = prover
                .prove_to_with_sub_proofs(stdin, Phase::Compress, &sub_proofs)
                .map_err(explain)?;
            let committed = proof.committed().as_bytes().to_vec();
            (Fresh::Compress(proof.export_compress_v5()?.0), committed)
        }
    };
    ensure!(
        committed == aggregated.statement.encode(),
        "the aggregator guest committed another statement than its function returns natively"
    );
    let vk_bundle = prover.vk_bundle()?;
    drop(sub_proofs);
    drop(prover);
    safety::trim_host_heap();
    Ok(AggregatorProof {
        fresh,
        vk_bundle,
        committed,
    })
}

/// Testing: what is done to the leaf proofs between the leaves and the aggregator, so that the
/// aggregator is given proofs it does not claim. Empty outside the negative tests.
#[derive(Clone, Debug, Default)]
pub struct RootFaults {
    /// Give this file as the proof of leaf `n` (from 1).
    pub replace: Vec<(usize, PathBuf)>,
    /// Exchange the proofs of two leaves.
    pub swap: Option<(usize, usize)>,
    /// Leave out the proof of a leaf.
    pub drop: Option<usize>,
}

impl RootFaults {
    fn apply(&self, roots: &mut Vec<Vec<u8>>) -> Result<()> {
        let index = |n: usize, len: usize| -> Result<usize> {
            ensure!((1..=len).contains(&n), "test fault: there is no leaf {n}");
            Ok(n - 1)
        };
        for (n, path) in &self.replace {
            let i = index(*n, roots.len())?;
            roots[i] = std::fs::read(path).with_context(|| format!("`{}`", path.display()))?;
        }
        if let Some((a, b)) = self.swap {
            let (a, b) = (index(a, roots.len())?, index(b, roots.len())?);
            roots.swap(a, b);
        }
        if let Some(n) = self.drop {
            let i = index(n, roots.len())?;
            roots.remove(i);
        }
        Ok(())
    }
}

/// Time and peak resident memory of each stage, appended to a private file as the run goes. A
/// stage whose work ran in a child process (a leaf in the emulator) has `-` for its peak.
pub struct Stages {
    path: PathBuf,
    open: Option<(String, Instant)>,
}

impl Stages {
    /// A new block in the stages file of `dir`, headed by `what`.
    pub fn new(dir: &Path, what: &str) -> Self {
        let stages = Self {
            path: dir.join(STAGES),
            open: None,
        };
        stages.append(&format!("# {what}\nstage\tseconds\tpeak_rss_mib"));
        stages
    }

    fn append(&self, line: &str) {
        use std::io::Write;
        // Best effort: the figures are a record, not a result.
        if let Ok(mut file) = std::fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(&self.path)
        {
            let _ = writeln!(file, "{line}");
        }
    }

    /// Close the stage that is open, if any, and open `name`.
    pub fn begin(&mut self, name: impl Into<String>) {
        self.end();
        // The peak restarts with the stage, where the kernel lets a process reset its own.
        let _ = std::fs::write("/proc/self/clear_refs", "5");
        self.open = Some((name.into(), Instant::now()));
    }

    /// Close the open stage; returns its seconds.
    pub fn end(&mut self) -> f64 {
        self.close(true)
    }

    /// Close a stage whose work ran in a child process: this process's peak says nothing of
    /// it, so none is written.
    pub fn end_of_child(&mut self) -> f64 {
        self.close(false)
    }

    fn close(&mut self, in_this_process: bool) -> f64 {
        let Some((name, started)) = self.open.take() else {
            return 0.0;
        };
        let seconds = started.elapsed().as_secs_f64();
        let peak = std::fs::read_to_string("/proc/self/status")
            .ok()
            .filter(|_| in_this_process)
            .and_then(|status| {
                let line = status.lines().find_map(|l| l.strip_prefix("VmHWM:"))?;
                line.split_whitespace().next()?.parse::<u64>().ok()
            })
            .map_or("-".to_string(), |kib| (kib / 1024).to_string());
        self.append(&format!("{name}\t{seconds:.1}\t{peak}"));
        seconds
    }
}

/// The proof kept in a leaf's directory, if it is this leaf's: a root of the leaf program that
/// verifies with exactly this leaf's record. `Ok(None)`: no file. `Err`: a file that is not.
fn stored_root(path: &Path, bundle: &[u8], record: &[u8]) -> Result<Option<Vec<u8>>, String> {
    let envelope = match std::fs::read(path) {
        Ok(bytes) => bytes,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(e.to_string()),
    };
    pico_verifier::verify(bundle, &envelope, record).map_err(|e| e.to_string())?;
    Ok(Some(envelope))
}

/// The leaves a command names, from 1, are leaves of this proof: a leaf that does not exist is
/// an error, never a command that does nothing.
fn leaves_exist(only: Option<&[usize]>, parts: usize) -> Result<()> {
    for &n in only.unwrap_or_default() {
        ensure!(
            (1..=parts).contains(&n),
            "there is no leaf {n}: this proof has {parts}"
        );
    }
    Ok(())
}

/// Count the stored leaves in the emulator and save each count for `prove_leaves`.
/// Only one batch is started at a time, and an error stops subsequent batches.
pub fn count_leaves(
    checked: &Checked,
    dir: &Path,
    settings: &Settings,
    only: Option<&[usize]>,
    term: &Terminal,
) -> Result<()> {
    let parts = checked.leaves.len();
    leaves_exist(only, parts)?;
    let costs = checked.costs();
    let selected: Vec<(usize, usize, _)> = checked
        .leaves
        .iter()
        .enumerate()
        .filter_map(|(i, done)| {
            let n = i + 1;
            (!only.is_some_and(|only| !only.contains(&n))).then_some((i, n, done))
        })
        .collect();
    if selected.is_empty() {
        return Ok(());
    }
    let mut stages = Stages::new(dir, "leaves, emulated");
    let total_threads = std::thread::available_parallelism()
        .map(NonZeroUsize::get)
        .unwrap_or(1)
        .min(rayon::current_num_threads().max(1));
    let plan = rows::plan_emulations(total_threads, crate::prove::host_mem_gib(), selected.len());
    let at_once = plan.at_once;
    let emulator = leaf::Emulated::new(
        std::env::current_exe()?,
        dir.to_path_buf(),
        settings.chunk_log2,
        plan.counters,
        at_once,
        // Counted for the tier this machine proves at. The prover a `cuda` build makes to
        // learn it is not kept: nothing is proved here. With two or more cards it is made
        // in a child, so that nothing of it stays on a card while this process lives.
        if cards_to_spread_over().len() >= 2 {
            tier_of_the_cards(dir, settings, term, &mut stages)?
        } else {
            proving_tier(&mut None, settings, term, &mut stages)?
        },
    )
    .with_workers(plan.workers);
    term.line(&format!(
        "counting for GPU cards of the {} GB tier, the one this machine proves at",
        leaf::tier_gb(emulator.tier)
    ));
    // A leaf of one declaration has no cut left: the planning run, which has the names,
    // refuses it by name and leaves the prompt to rewrite it.
    let over_row_limit_hint = |single_unit: bool| -> String {
        if single_unit {
            format!(
                "\nhint: this leaf is one declaration, which alone is larger than one proof \
                 holds. Plan the proof again (`pico-lean prove … --split always \
                 --execute-only`): that run names the declaration in {} (private) and leaves \
                 a prompt for a coding agent to rewrite its proof in {}.",
                dir.join("failure.log").display(),
                dir.with_file_name(crate::advice::PROMPT_FILE).display()
            )
        } else {
            String::new()
        }
    };
    let check_counted = |n: usize, single_unit: bool, counted: leaf::Counted, seconds: f64| {
        term.line(&format!(
            "leaf {n} of {parts}: executed in {seconds:.0} s, {} cycles in {} chunk(s), global \
             rows {} of the limit of one proof; commits the record of its native check",
            counted.cycles,
            counted.chunks,
            rows::percent(counted.rows, rows::LIMIT)
        ));
        let alone = over_row_limit_hint(single_unit);
        ensure!(
            counted.rows <= rows::LIMIT,
            "leaf {n} of {parts} is over the limit of global rows of one proof: it cannot be \
             proved, and the proof has to be planned again{alone}"
        );
        Ok(())
    };
    let run_one = |n: usize, units: &std::ops::Range<usize>| -> Result<()> {
        let start = Instant::now();
        let counted = emulator
            .count_stored(units)
            .with_context(|| format!("leaf {n} of {parts}"))?;
        check_counted(n, units.len() == 1, counted, start.elapsed().as_secs_f64())
    };
    if let &[(_, n, done)] = selected.as_slice() {
        stages.begin(format!("leaf {n}, emulated"));
        let res = run_one(n, &done.units);
        stages.end_of_child();
        return res;
    }
    // Dynamic LPT work-queue across `at_once` workers: heaviest leaves start first and fast
    // leaves never wait at a batch barrier before picking up the next leaf.
    let mut dispatch: Vec<usize> = (0..selected.len()).collect();
    if at_once.get() > 1 {
        dispatch.sort_by(|&a, &b| {
            costs[selected[b].0]
                .cycles
                .cmp(&costs[selected[a].0].cycles)
                .then_with(|| a.cmp(&b))
        });
    }
    stages.begin(format!(
        "{} leaves, emulated in parallel ({} at a time)",
        selected.len(),
        at_once
    ));
    let next = std::sync::atomic::AtomicUsize::new(0);
    let stop = std::sync::atomic::AtomicBool::new(false);
    let results: Vec<std::sync::Mutex<Option<Result<()>>>> = selected
        .iter()
        .map(|_| std::sync::Mutex::new(None))
        .collect();
    std::thread::scope(|scope| {
        for _ in 0..at_once.get() {
            scope.spawn(|| loop {
                if stop.load(std::sync::atomic::Ordering::Relaxed) {
                    break;
                }
                let step = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                let Some(&idx) = dispatch.get(step) else {
                    break;
                };
                let (_, n, done) = selected[idx];
                let res = run_one(n, &done.units);
                if res.is_err() {
                    stop.store(true, std::sync::atomic::Ordering::Relaxed);
                }
                *results[idx].lock().unwrap() = Some(res);
            });
        }
    });
    stages.end_of_child();
    for res in results {
        if let Some(res) = res.into_inner().unwrap() {
            res?;
        }
    }
    Ok(())
}

/// Why a leaf's count does not admit it to proving, as far as the way on differs.
#[derive(Clone, Copy, Debug)]
enum NoCount {
    /// The leaf was never run in the emulator.
    Missing,
    /// The count was taken on another input or at another chunk size.
    Stale,
    /// The count is good, and over the limit of one proof.
    OverLimit,
    /// The count was taken for cards of another memory tier than this prover's, which is the
    /// one given.
    OtherTier(GpuMemoryTier),
}

impl NoCount {
    /// What to do about it, after "leaf N is not proved". `--uncounted` is named only where
    /// it does something, and a count over the limit has no way on but another plan, which
    /// the refusal itself says.
    ///
    /// `chunk_log2`: the chunk size this run proves at, where it is not the one the split was
    /// planned at. A count holds for one chunk size, and a command without the option counts
    /// at the plan's: the command named here carries it, so that its count is the one this
    /// run asks for.
    fn advice(self, n: usize, chunk_log2: Option<u8>) -> String {
        let command = format!(
            "`pico-lean prove-leaf <OUT> --leaf {n} --execute-only{}{}`",
            chunk_log2.map_or(String::new(), |log2| format!(" --chunk-size-log2 {log2}")),
            crate::prove::gpu_flag()
        );
        match self {
            NoCount::Missing => format!(
                ". {command} runs it in the emulator and counts its global rows; --uncounted \
                 proves a leaf that has no count"
            ),
            NoCount::Stale => format!(
                ". {command} counts its global rows again, on the input in its directory and \
                 at the chunk size of that command"
            ),
            NoCount::OverLimit => String::new(),
            // `--uncounted` is not for this leaf: it has a count, for other cards.
            NoCount::OtherTier(proving) => format!(
                ". {command}, run on this machine, counts its global rows again for the cards \
                 here; on another machine it does with PICO_GPU_MEM={}gb set",
                leaf::tier_gb(proving)
            ),
        }
    }
}

/// The leaf prover of an invocation, made when it is first needed: its keys take seconds.
fn leaf_prover<'a>(
    prover: &'a mut Option<LeafProver>,
    settings: &Settings,
    term: &Terminal,
    stages: &mut Stages,
) -> Result<&'a mut LeafProver> {
    if prover.is_none() {
        term.line("keygen for the leaf program (whitelist mode)");
        stages.begin("leaf keygen");
        *prover = Some(LeafProver::new(settings)?);
        stages.end();
    }
    Ok(prover.as_mut().expect("made above"))
}

/// The memory tier this process proves leaves at. Pico cuts the records of some precompiles by
/// it, so a leaf's count of global rows holds for one tier.
///
/// A build with `cuda` has the tier from its cards, and Pico sets it when the prover is made:
/// there the prover comes first. Read before, the tier would latch at the default, and the
/// prover would then be refused on cards of the other tier. A build without `cuda` has no card
/// to ask: `PICO_GPU_MEM`, else the 32 GB tier.
fn proving_tier(
    prover: &mut Option<LeafProver>,
    settings: &Settings,
    term: &Terminal,
    stages: &mut Stages,
) -> Result<GpuMemoryTier> {
    if cfg!(feature = "cuda") {
        leaf_prover(prover, settings, term, stages)?;
    }
    Ok(get_prover_hardware_config().tier())
}

/// The memory tier of the cards, for a process that will not prove on them itself: one that
/// starts `prove-leaf` workers across card groups ([`prove_leaves`]), or that only counts for
/// them ([`count_leaves`]). It is asked of a child.
///
/// Only a prover made on the cards knows their tier ([`proving_tier`]), and a prover leaves
/// its memory pool on a card for as long as its process lives, whether the prover is dropped
/// or not. A process that made one to learn the tier, and then started its card workers, kept
/// most of the cards' memory from those workers. So the prover is made in a child
/// ([`card_tier_child`]), which prints the tier and ends, and the cards' memory goes with it.
/// This process makes no prover here and does not read Pico's hardware configuration, which
/// latches at its first reading: a prover made in it later still sets that configuration from the
/// cards.
///
/// The answer is held to the cards again where a proof depends on it. Each worker makes its
/// own prover on its own cards, and holds every leaf's count to the tier that prover sets
/// before it proves the leaf (`leaf::count_before_proving`): a tier that is wrong here is a
/// refused leaf, never a proof made at another tier than it was counted for.
///
/// Asked once in a process, and remembered.
fn tier_of_the_cards(
    dir: &Path,
    settings: &Settings,
    term: &Terminal,
    stages: &mut Stages,
) -> Result<GpuMemoryTier> {
    static ASKED: AskedOnce = AskedOnce(OnceLock::new());
    ASKED.get_or_ask(|| {
        term.line(
            "asking the cards for their memory tier in a process of its own, which gives \
             their memory back when it ends",
        );
        stages.begin("memory tier of the cards");
        let exe = std::env::current_exe()?;
        let tier = tier_from(tier_child(&exe, settings), &dir.join(TIER_LOG));
        stages.end_of_child();
        tier
    })
}

/// What a process has learned from a child: asked once, and remembered for as long as the
/// process lives.
struct AskedOnce(OnceLock<GpuMemoryTier>);

impl AskedOnce {
    /// The tier, from `ask` the first time and from memory afterwards. An `ask` that fails is
    /// not remembered: the next call asks again.
    fn get_or_ask(&self, ask: impl FnOnce() -> Result<GpuMemoryTier>) -> Result<GpuMemoryTier> {
        if let Some(tier) = self.0.get() {
            return Ok(*tier);
        }
        let tier = ask()?;
        Ok(*self.0.get_or_init(|| tier))
    }
}

/// The child that learns the cards' memory tier: this program, told how a leaf prover is set
/// up here, so that it makes the prover a process that proves leaves would make.
fn tier_child(exe: &Path, settings: &Settings) -> std::process::Command {
    let mut child = crate::precheck::child_of_this_process(exe);
    child
        .arg("__card-tier")
        .arg(settings.chunk_log2.to_string());
    if let Some(n) = settings.concurrency {
        child.arg("--concurrency").arg(n.to_string());
    }
    if let Some(n) = settings.emulation_workers {
        child.arg("--emulation-workers").arg(n.to_string());
    }
    child.stdin(std::process::Stdio::null());
    child
}

/// What the child that learns the tier prints before its answer, on a line of its own. In a
/// `cuda` build the making of a prover prints lines of its own to the same output, some from
/// the card library, whose buffer is written out only when the process ends: the answer is
/// neither the first line nor the last. It is found by this mark.
const CARD_TIER_MARK: &str = "pico-lean card tier: ";

/// Run `child` to its end and read the tier it prints, in GB, after [`CARD_TIER_MARK`].
/// Everything the child writes, to either output, goes to `log`, a private file, which
/// then shows what the child said; the answer is read from there.
fn tier_from(mut child: std::process::Command, log: &Path) -> Result<GpuMemoryTier> {
    const WHAT: &str = "the process that asks the cards for their memory tier";
    let cannot_write = || format!("cannot write `{}`", log.display());
    let file = std::fs::File::create(log).with_context(cannot_write)?;
    child.stdout(file.try_clone().with_context(cannot_write)?);
    child.stderr(file);
    let status = child
        .status()
        .with_context(|| format!("cannot start {WHAT}"))?;
    crate::precheck::not_a_verdict(status, WHAT)?;
    let said = std::fs::read(log).with_context(|| format!("cannot read `{}`", log.display()))?;
    let said = String::from_utf8_lossy(&said);
    if !status.success() {
        // It works on nothing private: it makes a prover of the leaf program, no more.
        let mut child = WorkerSaid::default();
        said.lines().for_each(|line| child.line(line));
        return Err(of_the_prover(anyhow!(
            "{WHAT} failed ({status}){}; details in {} (private). Nothing was proved",
            child.cause.map_or(String::new(), |why| format!(": {why}")),
            log.display()
        )));
    }
    tier_in(&said).with_context(|| {
        format!(
            "{WHAT} printed no tier this pico-lean knows; what it printed is in {} (private)",
            log.display()
        )
    })
}

/// The tier in what the child printed: what follows the last [`CARD_TIER_MARK`], to the end
/// of its line. Lines of anything else may stand before it and after it.
fn tier_in(said: &str) -> Option<GpuMemoryTier> {
    let (_, answer) = said.rsplit_once(CARD_TIER_MARK)?;
    let gb = answer.lines().next()?.trim();
    gb.parse().ok().and_then(leaf::tier_of_gb)
}

/// `pico-lean __card-tier <chunk log2>` with `--concurrency` and `--emulation-workers`, the child of
/// [`tier_of_the_cards`]: it learns the tier as a process that proves leaves does
/// ([`proving_tier`]), prints it in GB after [`CARD_TIER_MARK`], and ends. A `cuda` build makes the leaf prover for
/// it, and what that leaves on the cards is given back when this process ends.
pub fn card_tier_child(
    chunk_log2: u8,
    concurrency: Option<NonZeroUsize>,
    emulation_workers: Option<NonZeroUsize>,
) -> Result<()> {
    crate::precheck::end_with_parent();
    let settings = Settings {
        chunk_log2,
        concurrency,
        emulation_workers,
        uncounted: false,
        unchecked: Unchecked::default(),
    };
    if cfg!(feature = "cuda") {
        LeafProver::new(&settings)?;
    }
    // On a line of its own, written out at once: the parent finds it by its mark.
    use std::io::Write;
    let mut out = std::io::stdout().lock();
    let tier = leaf::tier_gb(get_prover_hardware_config().tier());
    writeln!(out, "{CARD_TIER_MARK}{tier}")?;
    out.flush()?;
    Ok(())
}

/// Parse `CUDA_VISIBLE_DEVICES` into individual card selectors.
fn parse_cuda_visible_devices(raw: &str) -> Vec<String> {
    let trimmed = raw.trim();
    if trimmed.is_empty() || trimmed == "-1" || trimmed.eq_ignore_ascii_case("none") {
        return Vec::new();
    }
    trimmed
        .split(',')
        .map(str::trim)
        .take_while(|s| !s.is_empty() && *s != "-1")
        .map(str::to_string)
        .collect()
}

/// Card selectors in the same order as the CUDA runtime's visible ordinals.
#[cfg(feature = "cuda")]
fn visible_gpu_cards() -> Vec<String> {
    use pico_vm::mle::cuda_mle::runtime::memory_manager::visible_device_count;

    let count = visible_device_count();
    match std::env::var_os("CUDA_VISIBLE_DEVICES") {
        Some(mask) => mask.to_str().map_or_else(Vec::new, |mask| {
            let mut cards = parse_cuda_visible_devices(mask);
            cards.truncate(count);
            cards
        }),
        None => (0..count).map(|ordinal| ordinal.to_string()).collect(),
    }
}

#[cfg(not(feature = "cuda"))]
fn visible_gpu_cards() -> Vec<String> {
    Vec::new()
}

/// Maximum number of GPU cards assigned to one `prove-leaf` worker process.
///
/// Pico's `LeafProver` drives every card visible in its `CUDA_VISIBLE_DEVICES` inside one
/// process (sharing one host memory pool, one pinned event pool, and one preparer pool across
/// those cards). Grouping up to four cards per leaf keeps a 1..=4-GPU host in a single process
/// without multiplying preparers or host RAM, avoids single-card straggler latency on heavy
/// leaves, and splits an 8-GPU host into two 4-card workers.
const MAX_CARDS_PER_WORKER: usize = 4;

/// Partition `cards` contiguously into balanced groups of at most `max_per_worker` cards,
/// producing at most `max_workers` groups.
///
/// With `1..=max_per_worker` cards, or when `max_workers == 1`, this returns one group (run
/// directly in-process under standalone `prove-leaf`, or in one child worker under `prove` so the
/// cards' resident memory is returned before `aggregate`). When two or more groups are formed (for
/// example, 8 cards -> two groups of 4, or 6 cards -> two groups of 3), [`cards`] is first capped
/// at `max_workers * max_per_worker` so no spawned worker ever receives more than `max_per_worker`
/// cards.
fn group_gpu_cards(
    cards: &[String],
    max_per_worker: usize,
    max_workers: usize,
) -> Vec<Vec<String>> {
    if cards.is_empty() || max_per_worker == 0 || max_workers == 0 {
        return Vec::new();
    }
    if max_workers == 1 || cards.len() <= max_per_worker {
        return vec![cards.to_vec()];
    }
    let usable = &cards[..cards.len().min(max_workers.saturating_mul(max_per_worker))];
    let groups = usable
        .len()
        .div_ceil(max_per_worker)
        .min(max_workers)
        .min(usable.len());
    let base = usable.len() / groups;
    let extra = usable.len() % groups;
    let mut start = 0;
    (0..groups)
        .map(|g| {
            let len = base + usize::from(g < extra);
            let slice = usable[start..start + len].to_vec();
            start += len;
            slice
        })
        .collect()
}

/// Partition `(leaf_number, weight)` items across worker groups with card counts `group_cards`
/// by greedy earliest finish time (`(load + weight) / cards`, LPT), preserving ascending leaf
/// order within each worker's bucket. Returns `(group_index, leaves)` for each non-empty bucket.
fn shard_leaves_by_cards(
    mut items: Vec<(usize, u64)>,
    group_cards: &[usize],
) -> Vec<(usize, Vec<usize>)> {
    if items.is_empty() || group_cards.is_empty() {
        return Vec::new();
    }
    let w = group_cards.len().min(items.len());
    let caps = &group_cards[..w];
    items.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
    let mut buckets: Vec<(u64, Vec<usize>)> = (0..w).map(|_| (0, Vec::new())).collect();
    for (leaf_n, weight) in items {
        let mut best = 0;
        for idx in 1..w {
            let lhs =
                u128::from(buckets[idx].0.saturating_add(weight)) * (caps[best].max(1) as u128);
            let rhs =
                u128::from(buckets[best].0.saturating_add(weight)) * (caps[idx].max(1) as u128);
            if lhs < rhs || (lhs == rhs && buckets[idx].0 < buckets[best].0) {
                best = idx;
            }
        }
        buckets[best].0 = buckets[best].0.saturating_add(weight);
        buckets[best].1.push(leaf_n);
    }
    buckets
        .into_iter()
        .enumerate()
        .filter_map(|(idx, (_, mut leaves))| {
            if leaves.is_empty() {
                None
            } else {
                leaves.sort_unstable();
                Some((idx, leaves))
            }
        })
        .collect()
}

/// Partition `(leaf_number, weight)` items into `workers` equal-capacity buckets by LPT.
#[cfg(test)]
fn shard_leaves_lpt(items: Vec<(usize, u64)>, workers: usize) -> Vec<Vec<usize>> {
    let caps = vec![1; workers.max(1)];
    shard_leaves_by_cards(items, &caps)
        .into_iter()
        .map(|(_, leaves)| leaves)
        .collect()
}

/// Guard env var preventing child GPU workers from recursively sharding.
const LEAF_WORKER_ENV: &str = "PICO_LEAN_LEAF_WORKER";

/// Whether this process works on cards for another `pico-lean` that started it: a `prove-leaf`
/// or `__prove-leaf-stream` ([`card_worker`]), or the `__aggregate` of a `prove`
/// ([`aggregate_on_a_card`]).
pub fn is_card_worker() -> bool {
    std::env::var_os(LEAF_WORKER_ENV).is_some()
}

/// The `prove-leaf` that proves `leaves` of the split stored under `out` on the card `card`.
/// It is a child of this process like a check or an emulation: it is handed this process's
/// id, and ends when this process does (`precheck::end_with_parent`, which `main` calls for
/// a worker).
///
/// `holds_out_alone`: this process holds the output directory alone, as `prove` does. The
/// worker is told so, and works under this process's lock, which would refuse it otherwise
/// (`exclusive::for_worker`).
fn card_worker(
    exe: &Path,
    out: &Path,
    card: &str,
    leaves: &[usize],
    settings: &Settings,
    threads: usize,
    holds_out_alone: bool,
) -> std::process::Command {
    let mut cmd = crate::precheck::child_of_this_process(exe);
    cmd.arg("prove-leaf").arg(out);
    // Without cards (`pretended_cards`) a worker proves as its build does.
    if cfg!(feature = "cuda") {
        cmd.arg("--gpu");
    }
    cmd.arg("--chunk-size-log2")
        .arg(settings.chunk_log2.to_string());
    if let Some(n) = settings.concurrency {
        cmd.arg("--concurrency").arg(n.to_string());
    }
    cmd.arg("--threads").arg(threads.to_string());
    if let Some(ew) = settings.emulation_workers {
        cmd.arg("--emulation-workers").arg(ew.to_string());
    }
    if settings.uncounted {
        cmd.arg("--uncounted");
    }
    for &leaf_n in leaves {
        cmd.arg("--leaf").arg(leaf_n.to_string());
    }
    cmd.env("CUDA_VISIBLE_DEVICES", card)
        .env(LEAF_WORKER_ENV, "1");
    // This process's own word, or none: never one that it inherited.
    if holds_out_alone {
        cmd.env(crate::exclusive::HELD_FOR_WORKERS_VAR, "1");
    } else {
        cmd.env_remove(crate::exclusive::HELD_FOR_WORKERS_VAR);
    }
    cmd
}

/// Temporary staged proof file written by `__prove-leaf-stream` while `split::run` is still
/// counting remaining leaves. Promoted atomically to [`ROOT`] (`root.v3`) ONLY after `plan.json`
/// is written on disk so `root.v3 => plan.json exists` always holds, even across `SIGKILL` or
/// pre-plan refusals.
pub const STREAM_PART_ROOT: &str = "root.v3.part";

/// Test-only streaming fault injection (`test-faults` builds only):
/// - `fail-group-0`: worker 0 fails on its first leaf while sibling worker(s) keep proving;
/// - `fail-second-leaf`: worker proves its first leaf normally, then fails on its second leaf;
/// - `fail-all`: every streaming worker fails on its first leaf;
/// - `die-idle-0`: worker 0 exits non-zero right after `READY` before reading any leaf;
/// - `crash-on-eof`: workers prove all leaves normally, then exit non-zero after stdin `EOF`;
/// - `write-part-only`: writes placeholder `.part` bytes without running STARK proving (for fast
///   pre-plan refusal `.part`-cleanup CLI tests).
#[cfg(feature = "test-faults")]
pub const STREAM_TEST_VAR: &str = "PICO_LEAN_TEST_STREAM";

#[cfg(feature = "test-faults")]
fn stream_test_mode() -> Option<String> {
    std::env::var(STREAM_TEST_VAR)
        .ok()
        .filter(|v| !v.is_empty())
}

#[cfg(not(feature = "test-faults"))]
fn stream_test_mode() -> Option<String> {
    None
}

/// Build a persistent streaming GPU worker (`__prove-leaf-stream`) bound to `card`.
fn stream_card_worker(
    exe: &Path,
    out: &Path,
    card: &str,
    worker_index: usize,
    settings: &Settings,
    threads: usize,
    holds_out_alone: bool,
) -> std::process::Command {
    let mut cmd = crate::precheck::child_of_this_process(exe);
    cmd.arg("__prove-leaf-stream")
        .arg(out)
        .arg("--worker-index")
        .arg(worker_index.to_string());
    if cfg!(feature = "cuda") {
        cmd.arg("--gpu");
    }
    cmd.arg("--chunk-size-log2")
        .arg(settings.chunk_log2.to_string());
    if let Some(n) = settings.concurrency {
        cmd.arg("--concurrency").arg(n.to_string());
    }
    cmd.arg("--threads").arg(threads.to_string());
    if let Some(ew) = settings.emulation_workers {
        cmd.arg("--emulation-workers").arg(ew.to_string());
    }
    cmd.env("CUDA_VISIBLE_DEVICES", card)
        .env(LEAF_WORKER_ENV, "1");
    if holds_out_alone {
        cmd.env(crate::exclusive::HELD_FOR_WORKERS_VAR, "1");
    } else {
        cmd.env_remove(crate::exclusive::HELD_FOR_WORKERS_VAR);
    }
    cmd
}

const STREAM_READY_MARK: &str = "pico-lean leaf-stream ready: ";
const STREAM_STARTED_MARK: &str = "pico-lean leaf-stream start: ";
const STREAM_DONE_MARK: &str = "pico-lean leaf-stream done: ";

fn write_protocol_line(proto_out: &mut std::fs::File, line: &str) -> Result<()> {
    use std::io::Write;
    let msg = format!("{line}\n");
    proto_out.write_all(msg.as_bytes())?;
    proto_out.flush()?;
    Ok(())
}

fn dup_stdout() -> Result<std::fs::File> {
    use std::io::Write;
    use std::os::fd::FromRawFd;
    std::io::stdout().flush().ok();
    // SAFETY: plain fd duplication; failure is checked.
    let dup = unsafe { libc::dup(1) };
    if dup < 0 {
        anyhow::bail!(
            "cannot duplicate stdout: {}",
            std::io::Error::last_os_error()
        );
    }
    Ok(unsafe { std::fs::File::from_raw_fd(dup) })
}

/// Prove one leaf directory whose lock the caller holds and write its root envelope to `out_path`
/// (`root.v3` in `prove_leaves`, or `root.v3.part` in `prove_leaf_stream_child`). Returns what
/// the caller says of it: the time, and the number of chunk proofs.
#[allow(clippy::too_many_arguments)]
fn prove_locked_leaf_to_path(
    prover: &mut Option<LeafProver>,
    settings: &Settings,
    term: &Terminal,
    stages: &mut Stages,
    leaf_dir: &Path,
    record: &[u8],
    input: &[Vec<u8>; 4],
    out_path: &Path,
    label: &str,
    stage_name: String,
    kept_note: &str,
) -> Result<String> {
    leaf_prover(prover, settings, term, stages)?;
    let log = leaf_dir.join(LEAF_LOG);
    stages.begin(stage_name);
    let proof = {
        let _quiet = safety::Redirect::to_file(&log)?;
        caught(|| {
            prove_leaf(
                prover.as_mut().expect("set above"),
                [&input[0], &input[1], &input[2], &input[3]],
            )
        })
    }
    .with_context(|| {
        format!(
            "{label} (guest output in {}, private){kept_note}",
            log.display()
        )
    })
    .map_err(|e| crate::advice::Kind::GuestOrProver.naming(e, &log))?;
    let seconds = stages.end();
    ensure!(
        proof.committed == record,
        "{label} committed another record than its native check returned"
    );
    crate::exclusive::write_whole(out_path, &proof.root_envelope)?;
    Ok(format!(
        "proved in {seconds:.0} s{}",
        proof
            .chunk_proofs
            .map_or(String::new(), |c| format!(", {c} chunk proof(s)"))
    ))
}

/// Child entry point for `pico-lean __prove-leaf-stream <OUT>`: initializes one `LeafProver` on
/// its assigned `CUDA_VISIBLE_DEVICES` (hiding the keygen cold start behind CPU leaf row
/// counting), proves leaf directories read line-by-line from `stdin` into temporary
/// [`STREAM_PART_ROOT`] files, and exits cleanly on `EOF` so all GPU `RESIDENT` memory is returned
/// to the OS before the aggregator runs.
pub fn prove_leaf_stream_child(dir: &Path, settings: &Settings, worker_index: usize) -> Result<()> {
    use std::io::BufRead;

    ensure!(
        is_card_worker(),
        "`__prove-leaf-stream` is an internal card worker command"
    );
    ensure!(dir.is_dir(), "`{}`: no split directory here", dir.display());

    let test_mode = stream_test_mode();
    let skip_prover_init = test_mode.as_deref().is_some_and(|m| {
        matches!(m, "fail-all" | "die-idle-0" | "write-part-only")
            || (m == "fail-group-0" && worker_index == 0)
    });

    let mut proto_out = dup_stdout()?;
    let term = Terminal::stderr()?;
    let mut stages = Stages::new(dir, "leaf-stream");
    let mut prover: Option<LeafProver> = None;
    let init_log = dir.join(format!("stream-worker-{worker_index}.log"));
    let tier = if skip_prover_init {
        pico_vm::emulator::riscv::record::gpu_memory_tier_from_env()
            .unwrap_or(GpuMemoryTier::Tier32GB)
    } else {
        let _quiet = safety::Redirect::to_file(&init_log)?;
        let tier = proving_tier(&mut prover, settings, &term, &mut stages)?;
        leaf_prover(&mut prover, settings, &term, &mut stages)?;
        tier
    };
    let bundle = if test_mode.as_deref() == Some("write-part-only") {
        Vec::new()
    } else {
        leaf_bundle()?
    };
    write_protocol_line(
        &mut proto_out,
        &format!("{STREAM_READY_MARK}{}", leaf::tier_gb(tier)),
    )?;
    if test_mode.as_deref() == Some("die-idle-0") && worker_index == 0 {
        anyhow::bail!("simulated idle GPU worker crash on worker 0");
    }

    let stdin = std::io::stdin();
    let mut leaves_seen = 0usize;
    for line in stdin.lock().lines() {
        let line = line.context("cannot read leaf stream request")?;
        // The leaf's directory, and how the plan names the leaf, for what is said of it.
        let line = line.trim();
        let (leaf_name, label) = line.split_once('\t').unwrap_or((line, "a leaf"));
        if leaf_name.is_empty() {
            continue;
        }
        ensure!(
            leaf_name.starts_with("leaf-")
                && !leaf_name.contains('/')
                && !leaf_name.contains('\\')
                && !leaf_name.contains(".."),
            "invalid streaming leaf directory `{leaf_name}`"
        );
        write_protocol_line(&mut proto_out, &format!("{STREAM_STARTED_MARK}{leaf_name}"))?;
        leaves_seen += 1;
        if test_mode.as_deref() == Some("fail-all")
            || (test_mode.as_deref() == Some("fail-group-0") && worker_index == 0)
            || (test_mode.as_deref() == Some("fail-second-leaf") && leaves_seen >= 2)
        {
            anyhow::bail!("simulated GPU worker failure on worker {worker_index} ({label})");
        }
        let leaf_dir = dir.join(leaf_name);
        let final_path = leaf_dir.join(ROOT);
        let part_path = leaf_dir.join(STREAM_PART_ROOT);
        let Some(_proving) = crate::exclusive::leaf_lock(&leaf_dir)? else {
            term.line(&format!(
                "{label}: another pico-lean is proving it (it holds {}); skipped",
                leaf_dir.join(crate::exclusive::LEAF_LOCK).display()
            ));
            write_protocol_line(&mut proto_out, &format!("{STREAM_DONE_MARK}{leaf_name}"))?;
            continue;
        };
        let record = std::fs::read(leaf_dir.join(leaf::RECORD))
            .with_context(|| format!("the record of {label}"))?;
        if test_mode.as_deref() == Some("write-part-only") {
            crate::exclusive::write_whole(&part_path, b"staged-part-placeholder")?;
            term.line(&format!("{label}: staged"));
            write_protocol_line(&mut proto_out, &format!("{STREAM_DONE_MARK}{leaf_name}"))?;
            continue;
        }
        if matches!(stored_root(&final_path, &bundle, &record), Ok(Some(_)))
            || matches!(stored_root(&part_path, &bundle, &record), Ok(Some(_)))
        {
            term.line(&format!(
                "{label}: its proof is already present and verifies; not proved again"
            ));
            write_protocol_line(&mut proto_out, &format!("{STREAM_DONE_MARK}{leaf_name}"))?;
            continue;
        }
        let input = leaf::read_input(&leaf_dir).with_context(|| format!("the input of {label}"))?;
        let counted = match leaf::count_before_proving_with_input(
            &leaf_dir,
            &input,
            settings.chunk_log2,
            rows::LIMIT,
            tier,
        ) {
            Ok(c) => c,
            Err(e) => {
                if e.downcast_ref::<leaf::TierMismatch>().is_some() {
                    return Err(e).with_context(|| {
                        format!(
                            "{label} cannot be proved on these cards: set PICO_GPU_MEM={}gb \
                                 so leaves are counted for this card tier",
                            leaf::tier_gb(tier)
                        )
                    });
                }
                return Err(e).with_context(|| format!("{label} is not proved"));
            }
        };
        term.line(&format!(
            "{label}: proving, {} cycles in {} chunk(s), global rows {} of the limit of one \
             proof",
            crate::prove::millions(counted.cycles),
            counted.chunks,
            rows::percent(counted.rows, rows::LIMIT)
        ));
        let proved = prove_locked_leaf_to_path(
            &mut prover,
            settings,
            &term,
            &mut stages,
            &leaf_dir,
            &record,
            &input,
            &part_path,
            label,
            leaf_name.to_string(),
            "",
        )?;
        // The process that started this one says so on the terminal: it knows whether the plan
        // is stored, and with it whether the proof is kept.
        write_protocol_line(
            &mut proto_out,
            &format!("{STREAM_DONE_MARK}{leaf_name}\t{proved}"),
        )?;
    }
    if test_mode.as_deref() == Some("crash-on-eof") {
        anyhow::bail!("simulated post-EOF teardown crash");
    }
    Ok(())
}

/// Whether `PICO_LEAN_PRETEND_CARDS` is active (`test-faults` builds only).
pub fn using_pretend_cards() -> bool {
    pretended_cards().is_some()
}

/// Total visible cards and `<= MAX_CARDS_PER_WORKER` GPU worker groups available for overlapping
/// GPU leaf proving with CPU leaf row counting (`(0, 0)` when not proving on cards).
pub fn streaming_cards_and_groups(gpu: bool, max_threads: usize) -> (usize, usize) {
    if (!gpu && pretended_cards().is_none()) || is_card_worker() {
        return (0, 0);
    }
    let cards = cards_to_spread_over();
    if cards.is_empty() {
        return (0, 0);
    }
    let groups = cards
        .len()
        .div_ceil(MAX_CARDS_PER_WORKER)
        .min(max_threads.max(1));
    (cards.len(), groups)
}

#[derive(Debug, Eq, PartialEq)]
struct QueuedLeaf {
    cycles: u64,
    seq: u64,
    leaf_name: String,
    part_path: PathBuf,
    final_path: PathBuf,
}

impl Ord for QueuedLeaf {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.cycles
            .cmp(&other.cycles)
            .then_with(|| other.seq.cmp(&self.seq))
    }
}

impl PartialOrd for QueuedLeaf {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

#[derive(Default)]
struct StreamState {
    queue: std::collections::BinaryHeap<QueuedLeaf>,
    next_seq: u64,
    closed: bool,
    aborted: bool,
    plan_committed: bool,
    alive_workers: usize,
    ready_parts: Vec<(String, PathBuf, PathBuf)>,
    committed_records: std::collections::HashMap<String, Vec<u8>>,
    bundle: Vec<u8>,
    first_error: Option<anyhow::Error>,
    /// The directory names of the plan's leaves, in order: the plan as it stood when this
    /// round of counting began, and once it is stored the stored one.
    plan: Vec<String>,
}

impl StreamState {
    /// The leaf whose directory is `leaf_name`, as the plan names it. A leaf that is cut in two
    /// while the leaves are counted moves the numbers of those after it.
    fn label(&self, leaf_name: &str) -> String {
        match self.plan.iter().position(|name| name == leaf_name) {
            Some(i) => format!("leaf {} of {}", i + 1, self.plan.len()),
            None => "a leaf".to_string(),
        }
    }
}

/// The directory names of leaves, in the order of `units`.
fn leaf_names<'a>(units: impl Iterator<Item = &'a std::ops::Range<usize>>) -> Vec<String> {
    units
        .map(|units| {
            leaf::leaf_dir(Path::new(""), units)
                .to_string_lossy()
                .into_owned()
        })
        .collect()
}

/// What a worker says after its mark that it is done with the leaf `leaf_name`: nothing for a
/// leaf it did not prove. `None` for any other line.
fn done_with<'a>(line: &'a str, leaf_name: &str) -> Option<&'a str> {
    let said = line
        .trim()
        .strip_prefix(STREAM_DONE_MARK)?
        .strip_prefix(leaf_name)?;
    if said.is_empty() {
        return Some(said);
    }
    said.strip_prefix('\t')
}

fn promote_verified_part(
    part_path: &Path,
    final_path: &Path,
    bundle: &[u8],
    expected_record: &[u8],
) -> Result<bool> {
    if matches!(
        stored_root(final_path, bundle, expected_record),
        Ok(Some(_))
    ) {
        let _ = std::fs::remove_file(part_path);
        return Ok(true);
    }
    match stored_root(part_path, bundle, expected_record) {
        Ok(Some(_)) => {
            std::fs::rename(part_path, final_path)
                .with_context(|| format!("cannot write `{}`", final_path.display()))?;
            Ok(true)
        }
        Ok(None) => Ok(false),
        Err(why) => {
            let _ = std::fs::remove_file(part_path);
            anyhow::bail!("the proof just made is not this leaf's proof ({why})")
        }
    }
}

fn clean_stream_part_files(split_dir: &Path) {
    if let Ok(entries) = std::fs::read_dir(split_dir) {
        for entry in entries.flatten() {
            if entry.file_name().to_string_lossy().starts_with("leaf-") {
                let _ = std::fs::remove_file(entry.path().join(STREAM_PART_ROOT));
            }
        }
    }
}

type SharedChild = std::sync::Arc<std::sync::Mutex<std::process::Child>>;

/// Supervisor for persistent `__prove-leaf-stream` GPU card-group workers that prove counted
/// leaves into temporary [`STREAM_PART_ROOT`] files in dynamic LPT order while remaining leaves
/// are still being counted on CPU, promoting completed proofs to [`ROOT`] (`root.v3`) only once
/// `plan.json` has been written.
pub struct StreamingLeafProver {
    out_root: PathBuf,
    split_dir: PathBuf,
    settings: Settings,
    gpu_threads_total: usize,
    holds_out_alone: bool,
    shared: std::sync::Arc<(std::sync::Mutex<StreamState>, std::sync::Condvar)>,
    children: std::sync::Arc<std::sync::Mutex<Vec<SharedChild>>>,
    drivers: std::sync::Mutex<Vec<std::thread::JoinHandle<()>>>,
    started: std::sync::Mutex<bool>,
    finished: bool,
}

impl StreamingLeafProver {
    pub fn new(
        out_root: PathBuf,
        split_dir: PathBuf,
        settings: Settings,
        gpu_threads_total: usize,
    ) -> Option<Self> {
        if settings.unchecked.own || is_card_worker() || cards_to_spread_over().is_empty() {
            return None;
        }
        Some(Self {
            out_root,
            split_dir,
            settings,
            gpu_threads_total: gpu_threads_total.max(1),
            holds_out_alone: crate::exclusive::holds_out_alone(),
            shared: std::sync::Arc::new((
                std::sync::Mutex::new(StreamState::default()),
                std::sync::Condvar::new(),
            )),
            children: std::sync::Arc::new(std::sync::Mutex::new(Vec::new())),
            drivers: std::sync::Mutex::new(Vec::new()),
            started: std::sync::Mutex::new(false),
            finished: false,
        })
    }

    /// Spawn persistent `__prove-leaf-stream` GPU workers once Stage A native leaf checks pass,
    /// hiding `LeafProver` keygen behind Stage B CPU leaf row counting.
    ///
    /// Never fails `split::run`: if spawning a worker fails, the unmasked error is recorded on
    /// `self` so CPU counting still finishes `plan.json` before `commit_plan_and_finish` reports
    /// the error.
    ///
    /// `plan` is the units of every leaf of the plan as it stands. Called again when leaves
    /// that were cut in two are counted, it starts nothing and takes the new plan's numbers.
    pub fn warm(&self, plan: &[std::ops::Range<usize>]) -> Result<()> {
        self.shared.0.lock().unwrap().plan = leaf_names(plan.iter());
        let mut started = self.started.lock().unwrap();
        if *started {
            return Ok(());
        }
        *started = true;
        let cards = cards_to_spread_over();
        let max_workers = plan.len().min(self.gpu_threads_total).max(1);
        let card_groups = group_gpu_cards(&cards, MAX_CARDS_PER_WORKER, max_workers);
        if card_groups.is_empty() {
            return Ok(());
        }
        let active_cards: usize = card_groups.iter().map(Vec::len).sum::<usize>().max(1);
        let exe = match std::env::current_exe() {
            Ok(exe) => exe,
            Err(e) => {
                self.shared.0.lock().unwrap().first_error = Some(e.into());
                return Ok(());
            }
        };
        if let Ok(term) = Terminal::stderr() {
            term.line(&format!(
                "warming {} GPU leaf worker(s) ({} GPU(s) total) in parallel with leaf row \
                 counting; a leaf proof made before the plan is stored is discarded if the \
                 run stops before then",
                card_groups.len(),
                active_cards
            ));
        }

        let mut drivers = self.drivers.lock().unwrap();
        for (worker_index, group) in card_groups.into_iter().enumerate() {
            let card = group.join(",");
            let threads_for_worker = (self.gpu_threads_total * group.len() / active_cards).max(1);
            let mut cmd = stream_card_worker(
                &exe,
                &self.out_root,
                &card,
                worker_index,
                &self.settings,
                threads_for_worker,
                self.holds_out_alone,
            );
            cmd.stdin(std::process::Stdio::piped())
                .stdout(std::process::Stdio::piped())
                .stderr(std::process::Stdio::piped());
            let mut child = match cmd
                .spawn()
                .with_context(|| format!("cannot spawn streaming GPU worker on device `{card}`"))
            {
                Ok(child) => child,
                Err(e) => {
                    let mut st = self.shared.0.lock().unwrap();
                    if st.first_error.is_none() {
                        st.first_error = Some(e);
                    }
                    continue;
                }
            };
            self.shared.0.lock().unwrap().alive_workers += 1;

            let mut child_stdin = child.stdin.take().expect("piped stdin");
            let child_stdout = child.stdout.take().expect("piped stdout");
            let child_stderr = child.stderr.take().expect("piped stderr");
            let child_arc = std::sync::Arc::new(std::sync::Mutex::new(child));
            self.children
                .lock()
                .unwrap()
                .push(std::sync::Arc::clone(&child_arc));

            let said = std::sync::Arc::new(std::sync::Mutex::new(WorkerSaid::default()));
            let said_stderr = std::sync::Arc::clone(&said);
            let card_stderr = card.clone();
            let term_stderr = Terminal::stderr().ok();
            let term_driver = Terminal::stderr().ok();
            let stderr_handle = std::thread::spawn(move || {
                use std::io::{BufRead, BufReader};
                let mut reader = BufReader::new(child_stderr);
                let mut bytes = Vec::new();
                loop {
                    bytes.clear();
                    match reader.read_until(b'\n', &mut bytes) {
                        Ok(0) | Err(_) => break,
                        Ok(_) => {
                            let line = String::from_utf8_lossy(&bytes);
                            let line = line.trim_end_matches(['\r', '\n']);
                            said_stderr.lock().unwrap().line(line);
                            if let Some(term) = &term_stderr {
                                term.line(&format!("[gpu {card_stderr}] {line}"));
                            }
                        }
                    }
                }
            });

            let mut stderr_handle = Some(stderr_handle);
            let shared = std::sync::Arc::clone(&self.shared);
            let driver = std::thread::spawn(move || {
                use std::io::{BufRead, BufReader, Write};

                // Record this worker's failure WITHOUT killing healthy sibling worker groups or
                // aborting CPU counting: siblings continue draining `queue` while `split::run`
                // finishes `plan.json`.
                let record_worker_exit = |err: Option<anyhow::Error>,
                                          shared: &(
                    std::sync::Mutex<StreamState>,
                    std::sync::Condvar,
                )| {
                    let (lock, cvar) = shared;
                    let mut st = lock.lock().unwrap();
                    st.alive_workers = st.alive_workers.saturating_sub(1);
                    if let Some(err) = err {
                        if !st.aborted && st.first_error.is_none() {
                            st.first_error = Some(err);
                        }
                    }
                    if st.alive_workers == 0 {
                        st.queue.clear();
                    }
                    cvar.notify_all();
                };

                let finish_child_error = |stderr_opt: &mut Option<std::thread::JoinHandle<()>>,
                                          context_leaf: Option<&str>|
                 -> anyhow::Error {
                    if let Some(h) = stderr_opt.take() {
                        let _ = h.join();
                    }
                    let status_res = child_arc.lock().unwrap().wait();
                    let why = std::mem::take(&mut *said.lock().unwrap()).why();
                    match status_res {
                        Ok(status) => {
                            if let Err(parent_gone) = crate::precheck::did_not_run(
                                status,
                                &format!("the streaming leaf worker on device `{card}`"),
                                "It stopped when its parent disappeared",
                            ) {
                                return parent_gone;
                            }
                            let leaf_note =
                                context_leaf.map_or(String::new(), |name| format!(" ({name})"));
                            of_the_prover(anyhow!(
                                "GPU worker on device `{card}`{leaf_note} failed ({status}){}",
                                why.map_or(String::new(), |w| format!(": {w}"))
                            ))
                        }
                        Err(e) => anyhow!(e).context(format!(
                            "cannot wait for streaming GPU worker on device `{card}`"
                        )),
                    }
                };

                let mut reader = BufReader::new(child_stdout);
                let mut line = String::new();
                let mut ready = false;
                loop {
                    line.clear();
                    match reader.read_line(&mut line) {
                        Ok(0) | Err(_) => break,
                        Ok(_) => {
                            if line.trim_start().starts_with(STREAM_READY_MARK) {
                                ready = true;
                                break;
                            }
                        }
                    }
                }
                if !ready {
                    drop(child_stdin);
                    let aborted = shared.0.lock().unwrap().aborted;
                    let err = if aborted {
                        if let Some(h) = stderr_handle.take() {
                            let _ = h.join();
                        }
                        let _ = child_arc.lock().unwrap().wait();
                        None
                    } else {
                        Some(finish_child_error(&mut stderr_handle, None))
                    };
                    record_worker_exit(err, &shared);
                    return;
                }

                let mut failed_leaf: Option<Option<String>> = None;
                loop {
                    let next_item = {
                        let (lock, cvar) = &*shared;
                        let mut st = lock.lock().unwrap();
                        loop {
                            if st.aborted {
                                break None;
                            }
                            if let Some(item) = st.queue.pop() {
                                break Some(item);
                            }
                            if st.closed {
                                break None;
                            }
                            st = cvar.wait(st).unwrap();
                        }
                    };
                    let Some(item) = next_item else {
                        break;
                    };

                    // Re-queue `item` without blaming `item.leaf_name` whenever this worker died
                    // while idle (detected either before writing to `child_stdin` or when stdout
                    // closes before `STREAM_STARTED_MARK` acknowledges `item.leaf_name`).
                    let requeue_idle_item = |item: QueuedLeaf| {
                        let (lock, cvar) = &*shared;
                        let mut st = lock.lock().unwrap();
                        if !st.aborted && st.alive_workers > 1 {
                            st.queue.push(item);
                            cvar.notify_one();
                        }
                    };

                    let died_idle = match child_arc.lock().unwrap().try_wait() {
                        Ok(Some(_)) | Err(_) => true,
                        Ok(None) => false,
                    };
                    if died_idle {
                        requeue_idle_item(item);
                        failed_leaf = Some(None);
                        break;
                    }

                    let label = |name: &str| shared.0.lock().unwrap().label(name);
                    let req = format!("{}\t{}\n", item.leaf_name, label(&item.leaf_name));
                    if child_stdin.write_all(req.as_bytes()).is_err()
                        || child_stdin.flush().is_err()
                    {
                        requeue_idle_item(item);
                        failed_leaf = Some(None);
                        break;
                    }
                    let expected_start = format!("{STREAM_STARTED_MARK}{}", item.leaf_name);
                    let mut got_started = false;
                    let mut done: Option<String> = None;
                    loop {
                        line.clear();
                        match reader.read_line(&mut line) {
                            Ok(0) | Err(_) => break,
                            Ok(_) => {
                                let trimmed = line.trim();
                                if trimmed == expected_start {
                                    got_started = true;
                                } else if let Some(said) = done_with(trimmed, &item.leaf_name) {
                                    got_started = true;
                                    done = Some(said.to_string());
                                    break;
                                }
                            }
                        }
                    }
                    if !got_started {
                        requeue_idle_item(item);
                        failed_leaf = Some(None);
                        break;
                    }
                    let Some(proved) = done else {
                        let _ = std::fs::remove_file(&item.part_path);
                        failed_leaf = Some(Some(label(&item.leaf_name)));
                        break;
                    };

                    // Leaf `.part` finished: if `plan.json` is already committed on disk, verify
                    // and atomically promote `.part -> root.v3` immediately so post-plan progress
                    // survives `SIGINT` or later errors; otherwise stage it in `ready_parts`.
                    let promote_err = {
                        let mut st = shared.0.lock().unwrap();
                        let label = st.label(&item.leaf_name);
                        let say = |kept: &str| {
                            if let Some(term) = term_driver.as_ref().filter(|_| !proved.is_empty())
                            {
                                term.line(&format!("[gpu {card}] {label}: {proved}; {kept}"));
                            }
                        };
                        if st.aborted {
                            let _ = std::fs::remove_file(&item.part_path);
                            None
                        } else if st.plan_committed {
                            match st.committed_records.get(&item.leaf_name) {
                                Some(expected_rec) => promote_verified_part(
                                    &item.part_path,
                                    &item.final_path,
                                    &st.bundle,
                                    expected_rec,
                                )
                                .map(|kept| {
                                    if kept {
                                        say("kept");
                                    }
                                })
                                .with_context(|| label.clone())
                                .err(),
                                None => {
                                    let _ = std::fs::remove_file(&item.part_path);
                                    None
                                }
                            }
                        } else {
                            say("to be kept once the plan is stored");
                            st.ready_parts
                                .push((item.leaf_name, item.part_path, item.final_path));
                            shared.1.notify_all();
                            None
                        }
                    };
                    if let Some(err) = promote_err {
                        record_worker_exit(Some(err), &shared);
                        drop(child_stdin);
                        if let Some(h) = stderr_handle.take() {
                            let _ = h.join();
                        }
                        let _ = child_arc.lock().unwrap().wait();
                        return;
                    }
                }

                drop(child_stdin);
                if let Some(leaf_ctx) = failed_leaf {
                    let aborted = shared.0.lock().unwrap().aborted;
                    let err = if aborted {
                        if let Some(h) = stderr_handle.take() {
                            let _ = h.join();
                        }
                        let _ = child_arc.lock().unwrap().wait();
                        None
                    } else {
                        Some(finish_child_error(&mut stderr_handle, leaf_ctx.as_deref()))
                    };
                    record_worker_exit(err, &shared);
                    return;
                }

                if let Some(h) = stderr_handle.take() {
                    let _ = h.join();
                }
                let exit_err = match child_arc.lock().unwrap().wait() {
                    Ok(status) if status.success() => None,
                    Ok(status) => {
                        let aborted = shared.0.lock().unwrap().aborted;
                        if aborted {
                            None
                        } else {
                            let why = std::mem::take(&mut *said.lock().unwrap()).why();
                            Some(
                                match crate::precheck::did_not_run(
                                    status,
                                    &format!("the streaming leaf worker on device `{card}`"),
                                    "It stopped when its parent disappeared",
                                ) {
                                    Err(parent_gone) => parent_gone,
                                    Ok(()) => of_the_prover(anyhow!(
                                        "GPU worker on device `{card}` failed ({status}){}",
                                        why.map_or(String::new(), |w| format!(": {w}"))
                                    )),
                                },
                            )
                        }
                    }
                    Err(e) => {
                        let aborted = shared.0.lock().unwrap().aborted;
                        if aborted {
                            None
                        } else {
                            Some(anyhow!(e).context(format!(
                                "cannot wait for streaming GPU worker on device `{card}`"
                            )))
                        }
                    }
                };
                record_worker_exit(exit_err, &shared);
            });
            drivers.push(driver);
        }
        Ok(())
    }

    /// Enqueue a counted leaf (`counted.rows <= row_limit`) in dynamic LPT order.
    ///
    /// If all streaming GPU workers have already failed, this is a no-op (`Ok(())`) so CPU leaf
    /// counting finishes uninterrupted and commits `plan.json` before the GPU error is reported.
    pub fn submit(&self, units: &std::ops::Range<usize>, counted: &leaf::Counted) -> Result<()> {
        let leaf_dir = leaf::leaf_dir(&self.split_dir, units);
        let leaf_name = leaf_dir
            .file_name()
            .and_then(|s| s.to_str())
            .context("invalid leaf directory name")?
            .to_string();
        let part_path = leaf_dir.join(STREAM_PART_ROOT);
        let final_path = leaf_dir.join(ROOT);
        let (lock, cvar) = &*self.shared;
        let mut st = lock.lock().unwrap();
        if st.aborted || st.alive_workers == 0 {
            return Ok(());
        }
        let seq = st.next_seq;
        st.next_seq += 1;
        let wait_name = if stream_test_mode().as_deref() == Some("write-part-only") {
            Some(leaf_name.clone())
        } else {
            None
        };
        st.queue.push(QueuedLeaf {
            cycles: counted.cycles,
            seq,
            leaf_name,
            part_path,
            final_path,
        });
        cvar.notify_one();
        if let Some(wait_name) = wait_name {
            let deadline = std::time::Instant::now() + std::time::Duration::from_secs(5);
            while !st.aborted
                && st.alive_workers > 0
                && !st.ready_parts.iter().any(|(n, _, _)| n == &wait_name)
            {
                let now = std::time::Instant::now();
                if now >= deadline {
                    break;
                }
                let (next, _) = cvar.wait_timeout(st, deadline - now).unwrap();
                st = next;
            }
        }
        Ok(())
    }

    /// Called ONLY after `split::run` has written `plan.json`, `agg-request.bin`, and
    /// `statement.bin` on disk:
    /// 1. Atomically promotes every already-verified `.part` file to `root.v3` and enables
    ///    immediate promotion for remaining in-flight/queued leaves;
    /// 2. Waits for all healthy GPU workers to drain the queue and exit on `EOF` (returning 100%
    ///    of GPU `RESIDENT` memory to the OS before `Aggregator` runs);
    /// 3. Removes any leftover `.part` files;
    /// 4. Returns `Ok(())` if every leaf in `checked.leaves` now has a valid `root.v3` (even if a
    ///    worker had a post-EOF teardown error), or else returns the recorded GPU worker error
    ///    with all promoted `root.v3` proofs preserved alongside `plan.json` for `prove-leaf`.
    pub fn commit_plan_and_finish(&mut self, checked: &Checked) -> Result<()> {
        self.finished = true;
        let bundle = leaf_bundle()?;
        let mut committed_records = std::collections::HashMap::with_capacity(checked.leaves.len());
        for done in &checked.leaves {
            let leaf_dir = leaf::leaf_dir(&self.split_dir, &done.units);
            if let Some(name) = leaf_dir.file_name().and_then(|s| s.to_str()) {
                committed_records.insert(name.to_string(), done.checked.record.encode().to_vec());
            }
        }

        let staged_before_plan = {
            let (lock, cvar) = &*self.shared;
            let mut st = lock.lock().unwrap();
            st.bundle = bundle.clone();
            st.committed_records = committed_records;
            st.plan = leaf_names(checked.leaves.iter().map(|done| &done.units));
            st.plan_committed = true;
            st.closed = true;
            cvar.notify_all();
            std::mem::take(&mut st.ready_parts)
        };

        let mut promotion_error: Option<anyhow::Error> = None;
        let mut kept_with_the_plan = 0usize;
        for (leaf_name, part_path, final_path) in staged_before_plan {
            let (expected, label) = {
                let st = self.shared.0.lock().unwrap();
                let expected = st.committed_records.get(&leaf_name).cloned();
                (expected, st.label(&leaf_name))
            };
            match expected {
                Some(expected_rec) => {
                    match promote_verified_part(&part_path, &final_path, &bundle, &expected_rec) {
                        Ok(kept) => kept_with_the_plan += usize::from(kept),
                        Err(e) if promotion_error.is_none() => {
                            promotion_error = Some(e.context(label));
                        }
                        Err(_) => {}
                    }
                }
                None => {
                    let _ = std::fs::remove_file(&part_path);
                }
            }
        }

        if kept_with_the_plan > 0 {
            if let Ok(term) = Terminal::stderr() {
                term.line(&format!(
                    "the plan is stored: {kept_with_the_plan} leaf proof(s) made before it are \
                     kept"
                ));
            }
        }

        let handles: Vec<_> = std::mem::take(&mut *self.drivers.lock().unwrap());
        for handle in handles {
            let _ = handle.join();
        }
        clean_stream_part_files(&self.split_dir);

        if let Some(err) = promotion_error {
            return Err(err);
        }

        let worker_err = self.shared.0.lock().unwrap().first_error.take();
        if let Some(err) = worker_err {
            let files = checked.leaves.iter().map(|done| {
                (
                    leaf::leaf_dir(&self.split_dir, &done.units).join(ROOT),
                    done.checked.record.encode().to_vec(),
                )
            });
            let (kept, _) = count_stored(&bundle, files);
            // If every leaf proof is already verified and promoted on disk (e.g. a worker crashed
            // during post-EOF cleanup after completing its last leaf), succeed without losing work.
            if kept == checked.leaves.len() {
                return Ok(());
            }
            if kept > 0 {
                if let Ok(term) = Terminal::stderr() {
                    term.line(&format!(
                        "{kept} of {} leaf proof(s) finished before the stop and are kept in {}; \
                         `pico-lean prove-leaf {}{}` continues with the remaining leaf(s)",
                        checked.leaves.len(),
                        self.split_dir.display(),
                        self.out_root.display(),
                        crate::prove::gpu_flag()
                    ));
                }
            }
            return Err(err);
        }
        Ok(())
    }

    /// Stop all streaming GPU workers immediately when `split::run` fails before writing
    /// `plan.json`, and remove only temporary [`STREAM_PART_ROOT`] files (never touching any
    /// committed `root.v3`).
    pub fn abort_before_plan(&mut self) {
        self.finished = true;
        {
            let (lock, cvar) = &*self.shared;
            let mut st = lock.lock().unwrap();
            st.aborted = true;
            st.closed = true;
            st.queue.clear();
            cvar.notify_all();
        }
        for child in self.children.lock().unwrap().iter() {
            let _ = child.lock().unwrap().kill();
        }
        let handles: Vec<_> = std::mem::take(&mut *self.drivers.lock().unwrap());
        for handle in handles {
            let _ = handle.join();
        }
        clean_stream_part_files(&self.split_dir);
    }
}

impl Drop for StreamingLeafProver {
    fn drop(&mut self) {
        if !self.finished {
            self.abort_before_plan();
        }
    }
}

/// What a card's worker wrote to stderr, read for why it failed: the last thing it wrote that
/// names a cause. That is its last `error:` line, or the line of a panic with the line after
/// it, which is the panic's message; a worker that wrote neither is taken at its last line.
#[derive(Default)]
struct WorkerSaid {
    cause: Option<String>,
    /// The line before was the first line of a panic: this one is its message.
    in_panic: bool,
    last: Option<String>,
}

impl WorkerSaid {
    fn line(&mut self, line: &str) {
        let line = line.trim_end();
        if line.trim().is_empty() {
            return;
        }
        if std::mem::take(&mut self.in_panic) {
            if let Some(cause) = &mut self.cause {
                cause.push(' ');
                cause.push_str(line.trim_start());
            }
        } else if line.starts_with("error:") {
            self.cause = Some(line.to_string());
        } else if line.contains("panicked at") {
            self.cause = Some(line.to_string());
            self.in_panic = true;
        }
        self.last = Some(line.to_string());
    }

    fn why(self) -> Option<String> {
        self.cause.or(self.last)
    }
}

/// Testing: the number of cards a `test-faults` build behaves as if it saw, so that leaf
/// proofs are spread over workers on a machine without cards, each worker proving as the
/// build does. `None` in any other build, and where the variable is not set.
#[cfg(feature = "test-faults")]
pub const PRETEND_CARDS_VAR: &str = "PICO_LEAN_PRETEND_CARDS";

fn pretended_cards() -> Option<Vec<String>> {
    #[cfg(feature = "test-faults")]
    if let Some(cards) = std::env::var(PRETEND_CARDS_VAR)
        .ok()
        .and_then(|n| n.parse::<usize>().ok())
    {
        return Some((0..cards).map(|card| card.to_string()).collect());
    }
    None
}

/// The cards this process can prove across: those a `cuda` build sees, none in any other
/// build (but see [`pretended_cards`]). Up to [`MAX_CARDS_PER_WORKER`] cards prove each leaf
/// together in this process; more than [`MAX_CARDS_PER_WORKER`] cards are split into balanced
/// groups of up to [`MAX_CARDS_PER_WORKER`] cards, one `prove-leaf` worker per group.
fn cards_to_spread_over() -> Vec<String> {
    pretended_cards().unwrap_or_else(visible_gpu_cards)
}

/// Prove leaves of a checked split, each from the input its native check was given, held to
/// the record that check returned, and keep each root in the leaf's directory. `dir` is
/// `private/split/`.
///
/// `only` names the leaves to prove, from 1; `None` is all of them. A leaf whose directory
/// already holds its proof is not proved again. `cards_needed_after`: another process proves on
/// this one's cards before this one ends, as `prove` has the aggregator proved, so this process
/// proves no leaf on them itself.
pub fn prove_leaves(
    checked: &Checked,
    dir: &Path,
    settings: &Settings,
    only: Option<&[usize]>,
    cards_needed_after: bool,
    term: &Terminal,
) -> Result<()> {
    let parts = checked.leaves.len();
    leaves_exist(only, parts)?;
    let mut stages = Stages::new(dir, "leaves");
    // The leaf program's keys are made once, and only if a leaf has to be proved.
    let mut prover: Option<LeafProver> = None;
    let bundle = leaf_bundle()?;
    let costs = checked.costs();

    // Child-process GPU leaf proving & multi-GPU leaf sharding:
    // - Up to `MAX_CARDS_PER_WORKER` (4) GPUs prove a single leaf together via Pico's multi-GPU
    //   pipeline, while 5+ GPUs partition into balanced groups of <= 4 cards (e.g. 2x4 on 8 GPUs).
    // - Under `prove` (`cards_needed_after`), even a single `1..=4`-GPU group
    //   (`min_groups = 1`) dispatches pending leaves to a child `prove-leaf` worker so child exit
    //   returns 100% of Pico's process-global `RESIDENT` GPU VRAM and pinned host memory to the OS
    //   before the child that proves the aggregator starts (`aggregate_on_a_card`). When only
    //   1 card group is formed, we skip `tier_of_the_cards` (`__card-tier`) so no throwaway
    //   `LeafProver` is constructed solely to weight multi-group shards.
    // - Under standalone `pico-lean prove-leaf`, this process exits immediately after proving
    //   leaves, so child workers are spawned only when sharding across 2+ card groups
    //   (`min_groups = 2`).
    let holds_out_alone = crate::exclusive::holds_out_alone();
    let min_groups = if cards_needed_after { 1 } else { 2 };
    if (cards_needed_after || !settings.unchecked.own)
        && !is_card_worker()
        && dir.join(crate::split::PLAN).is_file()
    {
        if let Some(out_root) = dir.parent().and_then(Path::parent).filter(|p| p.is_dir()) {
            let cards = cards_to_spread_over();
            let threads = rayon::current_num_threads();
            let max_groups = cards.len().div_ceil(MAX_CARDS_PER_WORKER).min(threads);
            if max_groups >= min_groups {
                use rayon::prelude::*;

                let candidates: Vec<(usize, usize, PathBuf, Vec<u8>)> = checked
                    .leaves
                    .iter()
                    .enumerate()
                    .filter_map(|(i, done)| {
                        let n = i + 1;
                        if only.is_some_and(|only| !only.contains(&n)) {
                            return None;
                        }
                        let leaf_dir = leaf::leaf_dir(dir, &done.units);
                        let record = done.checked.record.encode().to_vec();
                        Some((i, n, leaf_dir, record))
                    })
                    .collect();
                let pending: Vec<(usize, usize, PathBuf)> = candidates
                    .into_par_iter()
                    .filter_map(|(i, n, leaf_dir, record)| {
                        let path = leaf_dir.join(ROOT);
                        if matches!(stored_root(&path, &bundle, &record), Ok(Some(_))) {
                            None
                        } else {
                            Some((i, n, leaf_dir))
                        }
                    })
                    .collect();
                if !pending.is_empty() {
                    let card_groups =
                        group_gpu_cards(&cards, MAX_CARDS_PER_WORKER, pending.len().min(threads));
                    if card_groups.len() >= min_groups {
                        let shards: Vec<(usize, Vec<usize>)> = if card_groups.len() == 1 {
                            // A single `1..=4`-GPU worker takes every pending leaf: skip spawning
                            // `__card-tier` (`LeafProver` keygen) since there is nothing to shard,
                            // and let the child worker verify each leaf's stored count against its
                            // own proving tier.
                            let mut leaves: Vec<usize> =
                                pending.iter().map(|(_, n, _)| *n).collect();
                            leaves.sort_unstable();
                            vec![(0, leaves)]
                        } else {
                            // No prover in this process before its workers: it would keep its
                            // cards' memory from the workers on those cards.
                            let tier = tier_of_the_cards(dir, settings, term, &mut stages)?;
                            // Use counts for balancing when available. Workers check eligibility
                            // only after taking each leaf's lock, so a busy leaf can still be
                            // skipped.
                            let weighted = pending
                                .iter()
                                .map(|(i, n, leaf_dir)| {
                                    let cycles = leaf::count_before_proving(
                                        leaf_dir,
                                        settings.chunk_log2,
                                        rows::LIMIT,
                                        tier,
                                    )
                                    .map_or(costs[*i].cycles, |count| count.cycles);
                                    (*n, cycles)
                                })
                                .collect();
                            let group_sizes: Vec<usize> =
                                card_groups.iter().map(Vec::len).collect();
                            shard_leaves_by_cards(weighted, &group_sizes)
                        };
                        if shards.len() >= min_groups {
                            let active_cards: usize =
                                shards.iter().map(|(g, _)| card_groups[*g].len()).sum();
                            let exe = std::env::current_exe()?;
                            term.line(&format!(
                                "proving {} leaf(s) in parallel across {} GPU worker(s) ({} GPU(s) \
                                 total)",
                                pending.len(),
                                shards.len(),
                                active_cards
                            ));
                            stages.begin(format!(
                                "{} leaves across {} GPU workers ({} GPUs)",
                                pending.len(),
                                shards.len(),
                                active_cards
                            ));
                            let worker_results: Vec<Result<()>> = std::thread::scope(|scope| {
                                let handles: Vec<_> = shards
                                    .iter()
                                    .map(|(group_idx, leaves)| {
                                        let group = &card_groups[*group_idx];
                                        let card = group.join(",");
                                        let threads_for_worker =
                                            (threads * group.len() / active_cards.max(1)).max(1);
                                        let exe = exe.clone();
                                        let out_root = out_root.to_path_buf();
                                        let leaves = leaves.clone();
                                        scope.spawn(move || -> Result<()> {
                                            use std::io::{BufRead, BufReader};
                                            let mut cmd = card_worker(
                                                &exe,
                                                &out_root,
                                                &card,
                                                &leaves,
                                                settings,
                                                threads_for_worker,
                                                holds_out_alone,
                                            );
                                            cmd.stdin(std::process::Stdio::null())
                                                .stdout(std::process::Stdio::null())
                                                .stderr(std::process::Stdio::piped());
                                            let mut child = cmd.spawn().with_context(|| {
                                                format!(
                                                    "cannot spawn GPU worker on device `{card}`"
                                                )
                                            })?;
                                            let mut said = WorkerSaid::default();
                                            let mut read_failure = None;
                                            if let Some(stderr) = child.stderr.take() {
                                                let mut reader = BufReader::new(stderr);
                                                let mut bytes = Vec::new();
                                                loop {
                                                    bytes.clear();
                                                    match reader.read_until(b'\n', &mut bytes) {
                                                        Ok(0) => break,
                                                        Ok(_) => {
                                                            let line =
                                                                String::from_utf8_lossy(&bytes);
                                                            let line =
                                                                line.trim_end_matches(['\r', '\n']);
                                                            said.line(line);
                                                            term.line(&format!(
                                                                "[gpu {card}] {line}"
                                                            ));
                                                        }
                                                        Err(e) => {
                                                            read_failure = Some(e);
                                                            let _ = child.kill();
                                                            break;
                                                        }
                                                    }
                                                }
                                            }
                                            let status = child.wait()?;
                                            if let Some(e) = read_failure {
                                                return Err(e)
                                                    .context("cannot read GPU worker output");
                                            }
                                            // A worker that did not find this process as its parent
                                            // did none of its work: no verdict on a leaf.
                                            crate::precheck::did_not_run(
                                                status,
                                                &format!("the `prove-leaf` on device `{card}`"),
                                                &format!(
                                                    "It proved none of the leaves it was given \
                                                     ({leaves:?})"
                                                ),
                                            )?;
                                            if status.success() {
                                                return Ok(());
                                            }
                                            Err(of_the_prover(anyhow!(
                                                "GPU worker on device `{card}` (leaves {:?}) \
                                                 failed ({status}){}",
                                                leaves,
                                                said.why().map_or(String::new(), |why| format!(
                                                    ": {why}"
                                                ))
                                            )))
                                        })
                                    })
                                    .collect();
                                handles
                                    .into_iter()
                                    .map(|h| h.join().expect("GPU leaf worker thread panicked"))
                                    .collect()
                            });
                            stages.end_of_child();
                            for res in worker_results {
                                res?;
                            }
                            return Ok(());
                        }
                    }
                }
            }
        }
    }

    for (i, done) in checked.leaves.iter().enumerate() {
        let n = i + 1;
        if only.is_some_and(|only| !only.contains(&n)) {
            continue;
        }
        let leaf_dir = leaf::leaf_dir(dir, &done.units);
        let path = leaf_dir.join(ROOT);
        let record = done.checked.record.encode();
        // One run at a time on a leaf: another `prove-leaf` on this directory may be proving
        // it now, and would be proved over.
        let Some(_proving) = crate::exclusive::leaf_lock(&leaf_dir)
            .with_context(|| format!("leaf {n} of {parts}"))?
        else {
            term.line(&format!(
                "leaf {n} of {parts}: another pico-lean is proving it (it holds {}); skipped",
                leaf_dir.join(crate::exclusive::LEAF_LOCK).display()
            ));
            continue;
        };
        match stored_root(&path, &bundle, &record) {
            Ok(Some(_)) => {
                term.line(&format!(
                    "leaf {n} of {parts}: its proof is in {} and verifies; not proved again",
                    path.display()
                ));
                continue;
            }
            Ok(None) => {}
            Err(why) => term.line(&format!(
                "leaf {n} of {parts}: the file {} is not this leaf's proof ({why}); proving it \
                 again",
                path.display()
            )),
        }
        let input =
            leaf::read_input(&leaf_dir).with_context(|| format!("the input of leaf {n}"))?;
        // The run's exact count of global rows, taken in the emulator when the split was
        // checked: a leaf over the limit of one proof would be proved to its end and refused
        // at its root. The count holds for the memory tier it was taken for, and has to be
        // this prover's.
        let tier = proving_tier(&mut prover, settings, term, &mut stages)?;
        match leaf::count_before_proving_with_input(
            &leaf_dir,
            &input,
            settings.chunk_log2,
            rows::LIMIT,
            tier,
        ) {
            Ok(counted) => term.line(&format!(
                "leaf {n} of {parts}: proving, {} cycles in {} chunk(s), global rows {} of the \
                 limit of one proof",
                crate::prove::millions(counted.cycles),
                counted.chunks,
                rows::percent(counted.rows, rows::LIMIT)
            )),
            Err(e) if settings.uncounted && !leaf_dir.join(leaf::COUNT).is_file() => {
                term.line(&format!(
                    "leaf {n} of {parts}: proving, about {} cycles; WARNING: its global rows \
                     were not counted ({e:#}), and a run over the limit of one proof fails \
                     only at its end",
                    crate::prove::millions(costs[i].cycles)
                ))
            }
            Err(e) => {
                let limitless = || {
                    leaf::count_before_proving_with_input(
                        &leaf_dir,
                        &input,
                        settings.chunk_log2,
                        u64::MAX,
                        tier,
                    )
                };
                let why = if e.downcast_ref::<leaf::TierMismatch>().is_some() {
                    NoCount::OtherTier(tier)
                } else if !leaf_dir.join(leaf::COUNT).is_file() {
                    NoCount::Missing
                } else if limitless().is_ok() {
                    NoCount::OverLimit
                } else {
                    NoCount::Stale
                };
                // The size of this run, where a command without the option would take
                // another: the plan's.
                let planned = crate::prove::planned_chunk_log2(dir);
                let chunk_log2 = Some(settings.chunk_log2).filter(|log2| planned != Some(*log2));
                return Err(e).with_context(|| {
                    format!(
                        "leaf {n} of {parts} is not proved{}",
                        why.advice(n, chunk_log2)
                    )
                });
            }
        }
        let proved = prove_locked_leaf_to_path(
            &mut prover,
            settings,
            term,
            &mut stages,
            &leaf_dir,
            &record,
            &input,
            &path,
            &format!("leaf {n} of {parts}"),
            format!("leaf {n}"),
            ". The leaves proved so far are kept",
        )?;
        term.line(&format!("leaf {n} of {parts}: {proved}; kept"));
    }
    Ok(())
}

/// Of leaf proof files, each given with the record it must verify with: how many are that
/// leaf's proof, and which are not, by position, with the reason. A file that is not there is
/// neither.
fn count_stored(
    bundle: &[u8],
    files: impl Iterator<Item = (PathBuf, Vec<u8>)>,
) -> (usize, Vec<(usize, PathBuf, String)>) {
    use rayon::prelude::*;

    let items: Vec<(PathBuf, Vec<u8>)> = files.collect();
    let checked = items
        .into_par_iter()
        .enumerate()
        .map(|(i, (path, record))| {
            let res = stored_root(&path, bundle, &record);
            (i, path, res)
        })
        .collect::<Vec<_>>();
    let (mut proved, mut not) = (0, Vec::new());
    for (i, path, res) in checked {
        match res {
            Ok(Some(_)) => proved += 1,
            Ok(None) => {}
            Err(why) => not.push((i, path, why)),
        }
    }
    (proved, not)
}

/// How many leaves of a checked split have their proof under `dir` (`private/split/`). Each
/// file is looked at as [`prove_leaves`] and [`aggregate`] look at it, so the number is not one
/// of files: a file that is not its leaf's proof is named on the terminal and not counted.
pub fn proved_leaves(checked: &Checked, dir: &Path, term: &Terminal) -> Result<usize> {
    let parts = checked.leaves.len();
    let files = checked.leaves.iter().map(|done| {
        (
            leaf::leaf_dir(dir, &done.units).join(ROOT),
            done.checked.record.encode().to_vec(),
        )
    });
    let (proved, not) = count_stored(&leaf_bundle()?, files);
    for (i, path, why) in not {
        term.line(&format!(
            "leaf {} of {parts}: the file {} is not this leaf's proof ({why})",
            i + 1,
            path.display()
        ));
    }
    Ok(proved)
}

/// The leaf proofs of a checked split as the aggregator is about to be given them
/// ([`leaf_proofs`]), with what it will claim for them.
pub struct LeafProofs {
    request: Vec<u8>,
    records: Vec<Vec<u8>>,
    roots: Vec<Vec<u8>>,
    stages: Stages,
}

/// Read the leaf proofs of a checked split back from their files under `dir`
/// (`private/split/`), and hold what the aggregator will claim against them: a missing, stale
/// or foreign leaf proof is refused in seconds, by leaf and by file.
///
/// Nothing is proved here, and nothing of the output directory is changed but a private log:
/// `aggregate` asks before it takes `public/` over.
pub fn leaf_proofs(
    checked: &Checked,
    dir: &Path,
    settings: &Settings,
    faults: &RootFaults,
    term: &Terminal,
) -> Result<LeafProofs> {
    let parts = checked.leaves.len();
    let mut stages = Stages::new(dir, "aggregator");
    let root_path = |i: usize| leaf::leaf_dir(dir, &checked.leaves[i].units).join(ROOT);
    let mut roots = Vec::with_capacity(parts);
    for i in 0..parts {
        let path = root_path(i);
        match std::fs::read(&path) {
            Ok(bytes) => roots.push(bytes),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => anyhow::bail!(
                "leaf {} of {parts} has no proof yet ({} is missing): prove it first, with \
                 `pico-lean prove-leaf <OUT> --leaf {}{}`",
                i + 1,
                path.display(),
                i + 1,
                crate::prove::gpu_flag()
            ),
            Err(e) => {
                return Err(e)
                    .with_context(|| format!("leaf {} of {parts}: `{}`", i + 1, path.display()))
            }
        }
    }
    faults.apply(&mut roots)?;

    // What the aggregator will claim against the leaf proofs it is about to be given.
    let request = checked.request.encode();
    let records: Vec<Vec<u8>> = checked
        .leaves
        .iter()
        .map(|done| done.checked.record.encode().to_vec())
        .collect();
    if !settings.unchecked.own {
        stages.begin("claims against leaf proofs");
        let aggregated = native_claims(&request)
            .map_err(|e| reason_in_private_log(e, &dir.join(AGG_REFUSED_LOG)))?;
        ensure!(
            aggregated.statement == checked.statement,
            "the aggregator's function returns another statement than the split check did"
        );
        decode_roots(&roots)
            .and_then(|decoded| check_leaf_roots(&aggregated.claims, &decoded))
            .map_err(|m| match m.leaf {
                Some(i) => {
                    let file = if i < parts {
                        format!(" ({})", root_path(i).display())
                    } else {
                        String::new()
                    };
                    anyhow!(
                        "the proof given for leaf {} of {parts}{file} is not the one the \
                         aggregator will claim: {}. Nothing was proved",
                        i + 1,
                        m.why
                    )
                }
                None => anyhow!("{}. Nothing was proved", m.why),
            })?;
        stages.end();
        term.line(&format!(
            "aggregator: the {parts} leaf proof(s) are the ones it will claim"
        ));
    }
    Ok(LeafProofs {
        request,
        records,
        roots,
        stages,
    })
}

/// Prove the aggregator of a checked split over its leaf proofs, `given` as [`leaf_proofs`]
/// read and checked them.
///
/// With `wrap` the proof is made to the bundle gnark wraps.
pub fn aggregate(
    checked: &Checked,
    dir: &Path,
    settings: &Settings,
    given: LeafProofs,
    term: &Terminal,
    wrap: Option<wrap::System>,
) -> Result<AggregatorProof> {
    let LeafProofs {
        request,
        records,
        roots,
        mut stages,
    } = given;
    let log = dir.join(AGG_LOG);
    let proof = {
        let _quiet = safety::Redirect::to_file(&log)?;
        caught(|| {
            prove_aggregator_inner(
                settings,
                &request,
                &roots,
                &records,
                wrap,
                false,
                &mut |name, detail| {
                    stages.begin(format!("aggregator: {name}"));
                    term.line(&match detail.is_empty() {
                        true => format!("aggregator: {name}"),
                        false => format!("aggregator: {name}, {detail}"),
                    });
                },
            )
        })
    }
    .with_context(|| {
        format!(
            "the aggregator's proof was not made (Pico's output in {}, private). The leaf \
             proofs are kept",
            log.display()
        )
    })
    .map_err(|e| crate::advice::Kind::GuestOrProver.naming(e, &log))?;
    stages.end();
    drop(roots);
    drop(records);
    drop(request);
    safety::trim_host_heap();
    ensure!(
        proof.committed == checked.statement.encode(),
        "the aggregator committed another statement than its native check returned"
    );
    Ok(proof)
}

/// The card the aggregator is proved on, and a wrap of its proof with it: the first visible one.
/// `None` where no card is visible, or the build proves on none.
///
/// One card, because a further one costs more than it saves: each makes the program's keys once
/// more, about 6 s, and the aggregator's run is one chunk.
pub fn card_of_the_aggregator() -> Option<String> {
    cards_to_spread_over().into_iter().next()
}

/// The first card that `mask`, a value of `CUDA_VISIBLE_DEVICES`, makes visible; without a value,
/// card 0. `None` where the value names none.
fn first_visible_card(mask: Option<&std::ffi::OsStr>) -> Option<String> {
    match mask {
        Some(mask) => parse_cuda_visible_devices(mask.to_str()?)
            .into_iter()
            .next(),
        None => Some("0".to_string()),
    }
}

/// For `aggregate --gpu`, before anything of this process starts a thread or asks CUDA for its
/// cards: leave it the one card it proves on. CUDA reads the variable when it is first used and
/// not again, so a process that has counted its cards cannot do this for itself: `prove` starts a
/// child ([`aggregate_on_a_card`]).
pub fn see_one_card() {
    const VISIBLE: &str = "CUDA_VISIBLE_DEVICES";
    if cfg!(feature = "cuda") {
        if let Some(card) = first_visible_card(std::env::var_os(VISIBLE).as_deref()) {
            std::env::set_var(VISIBLE, card);
        }
    }
}

/// Why the process that proves the aggregator for a `prove` failed, for that `prove`
/// (`advice::error_for_the_parent`). Private.
const AGG_FAILURE: &str = "agg-failure.json";

/// For the child, before it ends on `e`: leave the error where the parent reads it. `dir` is
/// `private/split/`.
pub fn leave_failure(dir: &Path, e: &anyhow::Error) -> Result<()> {
    crate::exclusive::write_whole(
        &dir.join(AGG_FAILURE),
        &crate::advice::error_for_the_parent(e),
    )
}

/// The process that proves the aggregator of the split under `out` on `card`: a child of this
/// process like a card's worker, which ends with it. `holds_out_alone` as for [`card_worker`].
fn aggregator_child(
    exe: &Path,
    out: &Path,
    card: &str,
    settings: &Settings,
    wrap: Option<wrap::System>,
    faults: &[String],
    holds_out_alone: bool,
) -> std::process::Command {
    let mut cmd = crate::precheck::child_of_this_process(exe);
    cmd.arg("__aggregate").arg(out);
    if cfg!(feature = "cuda") {
        cmd.arg("--gpu");
    }
    cmd.arg("--chunk-size-log2")
        .arg(settings.chunk_log2.to_string())
        .arg("--threads")
        .arg(rayon::current_num_threads().to_string());
    if let Some(n) = settings.concurrency {
        cmd.arg("--concurrency").arg(n.to_string());
    }
    if let Some(n) = settings.emulation_workers {
        cmd.arg("--emulation-workers").arg(n.to_string());
    }
    if let Some(wrap) = wrap {
        cmd.arg(wrap.flag());
    }
    for fault in faults {
        cmd.arg("--fault").arg(fault);
    }
    cmd.env("CUDA_VISIBLE_DEVICES", card)
        .env(LEAF_WORKER_ENV, "1");
    if holds_out_alone {
        cmd.env(crate::exclusive::HELD_FOR_WORKERS_VAR, "1");
    } else {
        cmd.env_remove(crate::exclusive::HELD_FOR_WORKERS_VAR);
    }
    cmd
}

/// For `prove`, once its leaf workers have ended: prove the aggregator over the leaf proofs under
/// `dir` (`private/split/`) in a process that sees `card` alone, and leave its proof kept under
/// `private/release/`. The card's memory and what the process held of the host's are given back
/// when it ends, before gnark runs.
///
/// The child says its stages on this process's terminal. Its error comes back as this function's,
/// of the kind it had there.
pub fn aggregate_on_a_card(
    out: &Path,
    dir: &Path,
    card: &str,
    settings: &Settings,
    wrap: Option<wrap::System>,
    faults: &[String],
) -> Result<()> {
    let exe = std::env::current_exe()?;
    let holds_out_alone = crate::exclusive::holds_out_alone();
    run_aggregator_child(
        dir,
        aggregator_child(&exe, out, card, settings, wrap, faults, holds_out_alone),
    )
}

/// Run `child`, an [`aggregator_child`] or what a test puts in its place, to its end, and return
/// its error as it left it under `dir` ([`leave_failure`]). A child that left none printed its
/// error on this process's terminal, or was ended before it could.
fn run_aggregator_child(dir: &Path, mut child: std::process::Command) -> Result<()> {
    const WHAT: &str = "the process that proves the aggregator";
    let failure = dir.join(AGG_FAILURE);
    match std::fs::remove_file(&failure) {
        Err(e) if e.kind() != std::io::ErrorKind::NotFound => {
            return Err(e).with_context(|| format!("cannot remove `{}`", failure.display()))
        }
        _ => {}
    }
    let status = child
        .stdin(std::process::Stdio::null())
        .stdout(std::process::Stdio::null())
        .status()
        .with_context(|| format!("cannot start {WHAT}"))?;
    crate::precheck::not_a_verdict(status, WHAT)?;
    if status.success() {
        return Ok(());
    }
    let said = std::fs::read(&failure).ok();
    let _ = std::fs::remove_file(&failure);
    Err(said
        .and_then(|said| crate::advice::error_of_the_child(&said))
        .unwrap_or_else(|| {
            crate::advice::Kind::Other.of(anyhow!(
                "{WHAT} ended with an error ({status}). An `error:` line above, if there is one, \
                 is its reason; Pico's output is in {} (private). The leaf proofs are kept, and \
                 `pico-lean aggregate` goes on from them",
                dir.join(AGG_LOG).display()
            ))
        }))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_aggregator_is_given_the_first_visible_card() {
        let first = |mask: Option<&str>| first_visible_card(mask.map(std::ffi::OsStr::new));
        assert_eq!(first(None).as_deref(), Some("0"));
        assert_eq!(first(Some("5,2,7")).as_deref(), Some("5"));
        assert_eq!(first(Some(" GPU-8f1c , 1")).as_deref(), Some("GPU-8f1c"));
        for none in ["", "-1", "none", "-1,3"] {
            assert_eq!(first(Some(none)), None, "{none}");
        }
    }

    #[test]
    fn the_aggregators_child_sees_one_card_and_is_told_how_to_prove() {
        let settings = Settings {
            chunk_log2: 22,
            concurrency: NonZeroUsize::new(2),
            emulation_workers: None,
            uncounted: false,
            unchecked: Unchecked::default(),
        };
        let wrap = Some(wrap::System::Plonk);
        let faults = ["leaf-root-drop:2".to_string()];
        let child = aggregator_child(
            Path::new("pico-lean"),
            Path::new("out"),
            "5",
            &settings,
            wrap,
            &faults,
            true,
        );
        let args: Vec<_> = child.get_args().map(|a| a.to_str().unwrap()).collect();
        assert_eq!(args[..2], ["__aggregate", "out"]);
        assert_eq!(args.contains(&"--gpu"), cfg!(feature = "cuda"));
        for pair in [
            ["--chunk-size-log2", "22"],
            ["--concurrency", "2"],
            ["--fault", "leaf-root-drop:2"],
        ] {
            assert!(args.windows(2).any(|at| at == pair), "{pair:?}: {args:?}");
        }
        assert!(args.contains(&"--plonk") && !args.contains(&"--emulation-workers"));
        let env = |name: &str| {
            let (_, value) = child.get_envs().find(|(key, _)| *key == name).unwrap();
            value.unwrap().to_str().unwrap().to_string()
        };
        assert_eq!(env("CUDA_VISIBLE_DEVICES"), "5");
        assert_eq!(env(LEAF_WORKER_ENV), "1");
        assert_eq!(env(crate::exclusive::HELD_FOR_WORKERS_VAR), "1");
        // Where this process does not hold the directory alone, it does not say that it does.
        let untold = aggregator_child(
            Path::new("pico-lean"),
            Path::new("out"),
            "5",
            &settings,
            None,
            &[],
            false,
        );
        let held = std::ffi::OsStr::new(crate::exclusive::HELD_FOR_WORKERS_VAR);
        assert!(untold
            .get_envs()
            .any(|(key, value)| key == held && value.is_none()));
        assert_eq!(
            env(crate::precheck::PARENT_VAR),
            std::process::id().to_string()
        );
    }

    /// The end of the child that proves the aggregator, as `prove` ends on it: its error with its
    /// kind, or, where it left none, that its reason is what it printed. An error that an earlier
    /// run left is not taken for this one's.
    #[cfg(unix)]
    #[test]
    fn a_failed_aggregator_child_is_reported_with_the_error_it_left() {
        use crate::advice::{error_for_the_parent, kind_of, Kind};
        let tmp = tempfile::tempdir().unwrap();
        let (dir, failure) = (tmp.path(), tmp.path().join(AGG_FAILURE));
        let run = |script: &str| {
            let mut child = std::process::Command::new("sh");
            child.args(["-c", script]).current_dir(dir);
            run_aggregator_child(dir, child)
        };
        run("exit 0").unwrap();
        let of = |text: &str| Kind::CardMemory.of(anyhow!("{text}"));
        std::fs::write(
            dir.join("left"),
            error_for_the_parent(&of("card 0 is held")),
        )
        .unwrap();
        let e = run(&format!("cp left {AGG_FAILURE}; exit 1")).unwrap_err();
        assert_eq!(
            (kind_of(&e), e.to_string()),
            (Kind::CardMemory, "card 0 is held".into())
        );
        assert!(!failure.exists());
        // No error left, by a child that ended by itself and by one that was killed.
        for script in ["exit 1", "kill -KILL $$"] {
            leave_failure(dir, &of("an earlier run's")).unwrap();
            let e = run(script).unwrap_err();
            assert_eq!(kind_of(&e), Kind::Other, "{e}");
            let said = e.to_string();
            assert!(
                said.contains("ended with an error (") && said.contains(AGG_LOG),
                "{said}"
            );
            assert!(
                !said.contains("an earlier run's") && !failure.exists(),
                "{said}"
            );
        }
    }

    /// Pico's refusals of the aggregator's run name the leaf, counted from 1 as everywhere in
    /// this tool; the SDK counts claims and sub-proofs from 0.
    #[test]
    fn picos_refusals_name_the_leaf() {
        let said = |reason| explain(ProveError::ClaimsMismatch { reason }).to_string();
        let extra = said(ClaimMismatch::ExtraSubProof {
            claims: 2,
            sub_proofs: 3,
            index: 2,
        });
        assert!(
            extra.contains("claims 2 leaf proof(s) and 3 are given"),
            "{extra}"
        );
        assert!(extra.contains("the one in place 3"), "{extra}");
        let order = said(ClaimMismatch::WrongOrder { index: 0 });
        assert!(order.contains("the proof given for leaf 1 is the first out of place"));
        let output = said(ClaimMismatch::AnotherOutput {
            claim: 1,
            sub_proof: 0,
            claimed: [1; 32],
            committed: [2; 32],
        });
        assert!(
            output.contains("the proof given for leaf 1 committed another record"),
            "{output}"
        );
        assert!(output.ends_with("claims for leaf 2"), "{output}");
        let none = explain(ProveError::SubProofsMissing { committed: [1; 8] }).to_string();
        assert_eq!(none, "the aggregator claims leaf proofs and none was given");
    }

    /// With this file's comparison off, Pico's prover refuses the same wrong leaf proofs
    /// itself, by leaf, before anything is proved: when it takes a stored proof as a sub-proof,
    /// or when the guest's claims are not the sub-proofs given.
    #[test]
    #[ignore = "needs PICO_LEAN_PROVED_SPLIT"]
    fn real_leaf_proofs_pico_refuses_what_the_aggregator_does_not_claim() {
        let Some((_, checked, files)) = proved_split() else {
            return;
        };
        let request = checked.request.encode();
        let records: Vec<Vec<u8>> = checked
            .leaves
            .iter()
            .map(|l| l.checked.record.encode().to_vec())
            .collect();
        let settings = Settings {
            chunk_log2: 23,
            concurrency: Some(NonZeroUsize::MIN),
            emulation_workers: None,
            uncounted: false,
            unchecked: Unchecked { own: true },
        };
        let refused = |roots: &[Vec<u8>]| {
            prove_aggregator(&settings, &request, roots, &records, None, &mut |_, _| {})
                .err()
                .expect("refused")
                .to_string()
        };
        // Exchanged: the first is not a proof of leaf 1's record.
        let mut exchanged = files.clone();
        exchanged.swap(0, 1);
        let e = refused(&exchanged);
        assert!(e.contains("the proof given for leaf 1 is not a proof of that leaf's record"));
        // One left out: the guest claims a leaf that no sub-proof backs.
        let mut fewer = files.clone();
        fewer.pop();
        let e = refused(&fewer);
        assert!(
            e.contains(&format!(
                "none of them is the proof of leaf {}",
                files.len()
            )),
            "{e}"
        );
    }

    #[test]
    fn a_named_leaf_must_exist() {
        leaves_exist(None, 2).unwrap();
        leaves_exist(Some(&[1, 2]), 2).unwrap();
        for missing in [0, 3, 99] {
            let e = leaves_exist(Some(&[1, missing]), 2).unwrap_err();
            assert_eq!(
                e.to_string(),
                format!("there is no leaf {missing}: this proof has 2")
            );
        }
    }

    #[test]
    fn test_faults_move_the_leaf_proofs() {
        let roots = || vec![vec![1u8], vec![2], vec![3]];
        let mut r = roots();
        RootFaults::default().apply(&mut r).unwrap();
        assert_eq!(r, roots());
        let swap = RootFaults {
            swap: Some((1, 3)),
            ..Default::default()
        };
        swap.apply(&mut r).unwrap();
        assert_eq!(r, [vec![3u8], vec![2], vec![1]]);
        let drop = RootFaults {
            drop: Some(2),
            ..Default::default()
        };
        drop.apply(&mut r).unwrap();
        assert_eq!(r, [vec![3u8], vec![1]]);
        let none = RootFaults {
            drop: Some(4),
            ..Default::default()
        };
        assert!(none.apply(&mut roots()).is_err());
    }

    /// The `--out` directory of a finished `prove --split` of two or more leaves, made with the
    /// embedded guests, for the tests that need real leaf proofs: `tests/run_split_prove.sh`
    /// makes one and runs them on it. They take seconds, and nothing is proved. `None`, with a
    /// line that says what is missing, when no directory is named: those tests are ignored
    /// unless asked for, and asked for without one they end here.
    fn proved_split() -> Option<(PathBuf, Checked, Vec<Vec<u8>>)> {
        let Some(out) = std::env::var_os("PICO_LEAN_PROVED_SPLIT") else {
            eprintln!(
                "not run: PICO_LEAN_PROVED_SPLIT has to name the --out directory of a finished \
                 `prove --split` of two or more leaves"
            );
            return None;
        };
        let dir = PathBuf::from(out).join("private/split");
        let checked = crate::split::load(&dir, 23).unwrap();
        let files = checked
            .leaves
            .iter()
            .map(|l| std::fs::read(leaf::leaf_dir(&dir, &l.units).join(ROOT)).unwrap())
            .collect();
        Some((dir, checked, files))
    }

    /// Every refusal of [`check_leaf_roots`], one at a time and each for its own reason, and
    /// what a leaf's directory may hold as its proof: this leaf's, and not another leaf's.
    #[test]
    #[ignore = "needs PICO_LEAN_PROVED_SPLIT"]
    fn real_leaf_proofs_each_wrong_one_is_refused_for_its_own_reason() {
        use pico_mle_core::p3_field::PrimeCharacteristicRing;
        use pico_vm::{
            emulator::recursion::public_values::RECURSION_PUBLIC_VALUES_COL_MAP as COL,
            mle::machine::recursion::Kb,
        };
        let Some((dir, checked, files)) = proved_split() else {
            return;
        };
        let claims = native_claims(&checked.request.encode()).unwrap().claims;
        let roots = || decode_roots(&files).unwrap();
        check_leaf_roots(&claims, &roots()).unwrap();

        let refuse = |roots: &[ProofWithVk], leaf: Option<usize>, why: &str| {
            let e = check_leaf_roots(&claims, roots).unwrap_err();
            assert_eq!(e.leaf, leaf, "{}", e.why);
            assert!(e.why.contains(why), "`{why}` not in `{}`", e.why);
        };
        let mut r = roots();
        r.swap(0, 1);
        refuse(&r, Some(0), "it is the proof of leaf 2");
        let mut r = roots();
        r.pop();
        refuse(&r, None, "are given");

        // One public value of leaf 2's proof changed: the reason is that value's, and where no
        // comparison names it, the proof no longer verifies.
        let is_recursion = |set: &[Kb]| {
            pico_verifier::public_values::recursion_public_values(&[set.to_vec()]).is_ok()
        };
        let changed = |at: usize| {
            let mut r = roots();
            let values = r[1]
                .0
                .public_values
                .iter_mut()
                .find(|set| is_recursion(set))
                .expect("a root has the recursion's public values");
            values[at] += Kb::ONE;
            r
        };
        let program = changed(COL.riscv_vk_digest[0]);
        refuse(&program, Some(1), "a proof of another program");
        let record = changed(COL.committed_value_digest[0].0[0]);
        refuse(&record, Some(1), "committed another record");
        let incomplete = changed(COL.flag_complete);
        refuse(&incomplete, Some(1), "not the proof of a complete run");
        let claiming = changed(COL.deferred_proofs_digest[0]);
        refuse(&claiming, Some(1), "claimed other proofs itself");
        refuse(&changed(COL.vk_root[0]), Some(1), "another whitelist");
        refuse(&changed(COL.global_row_count), Some(1), "does not verify");

        // What is kept in a leaf's directory: this leaf's proof, and not another leaf's.
        let bundle = leaf_bundle().unwrap();
        let path = |i: usize| leaf::leaf_dir(&dir, &checked.leaves[i].units).join(ROOT);
        let record = |i: usize| checked.leaves[i].checked.record.encode();
        assert!(stored_root(&path(0), &bundle, &record(0))
            .unwrap()
            .is_some());
        assert!(stored_root(&path(1), &bundle, &record(0)).is_err());
    }

    /// With no bundle nothing verifies, so this holds only the two ends: no file is no proof,
    /// and a file that is none is refused. That a real proof of another leaf is refused takes
    /// real proofs: the test above.
    #[test]
    fn a_file_that_is_no_proof_is_not_a_stored_leaf_proof() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join(ROOT);
        // No file: nothing to use again. A file that is no proof: refused, with a reason.
        assert_eq!(stored_root(&path, &[], &[]).unwrap(), None);
        std::fs::write(&path, b"not a proof").unwrap();
        assert!(stored_root(&path, &[], &[]).is_err());
    }

    /// The leaf proofs are counted by looking at them: a file under the name of a proof that is
    /// not one is reported, not counted.
    #[test]
    #[cfg(pico_lean_embedded_elf)]
    fn a_file_that_is_no_proof_is_not_counted_as_a_leaf_proof() {
        let dir = tempfile::tempdir().unwrap();
        let (missing, cut) = (dir.path().join("a.v3"), dir.path().join("b.v3"));
        std::fs::write(&cut, vec![0u8; 1000]).unwrap();
        let files = [(missing, vec![1u8]), (cut.clone(), vec![2u8])];
        let (proved, not) = count_stored(&leaf_bundle().unwrap(), files.into_iter());
        assert_eq!(proved, 0);
        assert_eq!(not.len(), 1);
        assert_eq!((not[0].0, &not[0].1), (1, &cut));
    }

    #[test]
    fn the_leaf_proofs_are_counted_against_the_claims() {
        let claim = Claim {
            leaf_id: [0; 8],
            record_digest: [0; 32],
        };
        let e = check_leaf_roots(&[claim], &[]).unwrap_err();
        assert_eq!(e.leaf, None);
        assert!(
            e.why.contains("claims 1 leaf proof(s) and 0 are given"),
            "{}",
            e.why
        );
        let e = decode_roots(&[vec![0u8; 8]]).unwrap_err();
        assert_eq!(e.leaf, Some(0));
    }

    #[test]
    fn uncounted_is_offered_only_to_a_leaf_without_a_count() {
        let missing = NoCount::Missing.advice(3, None);
        assert!(missing.contains("--leaf 3 --execute-only"), "{missing}");
        assert!(missing.contains("--uncounted"), "{missing}");
        // A count on another input or at another chunk size: counting again helps, and
        // `--uncounted` would not be taken.
        let stale = NoCount::Stale.advice(3, None);
        assert!(stale.contains("--leaf 3 --execute-only"), "{stale}");
        assert!(!stale.contains("--uncounted"), "{stale}");
        // Over the limit: neither helps.
        assert_eq!(NoCount::OverLimit.advice(3, None), "");
        // Counted for other cards: counted again for these, and never proved uncounted.
        let tier = NoCount::OtherTier(GpuMemoryTier::Tier24GB).advice(3, None);
        assert!(tier.contains("--leaf 3 --execute-only"), "{tier}");
        assert!(tier.contains("PICO_GPU_MEM=24gb"), "{tier}");
        assert!(!tier.contains("--uncounted"), "{tier}");
    }

    // A count holds for one chunk size. Where the run proves at another size than the plan's,
    // the command that counts again has to be given that size too: without the option it
    // counts at the plan's, and the leaf is refused as before.
    #[test]
    fn the_command_that_counts_again_counts_at_the_chunk_size_of_this_run() {
        for why in [
            NoCount::Missing,
            NoCount::Stale,
            NoCount::OtherTier(GpuMemoryTier::Tier24GB),
        ] {
            let at_the_plans = why.advice(3, None);
            assert!(
                !at_the_plans.contains("--chunk-size-log2"),
                "{at_the_plans}"
            );
            let at_another = why.advice(3, Some(22));
            assert!(
                at_another.contains(&format!(
                    "`pico-lean prove-leaf <OUT> --leaf 3 --execute-only --chunk-size-log2 22{}`",
                    crate::prove::gpu_flag()
                )),
                "{at_another}"
            );
        }
        assert_eq!(NoCount::OverLimit.advice(3, Some(22)), "");
    }

    #[test]
    fn stage_times_go_to_a_private_file() {
        let dir = tempfile::tempdir().unwrap();
        let mut stages = Stages::new(dir.path(), "test");
        stages.begin("one");
        stages.begin("two");
        stages.end();
        assert_eq!(stages.end(), 0.0);
        let text = std::fs::read_to_string(dir.path().join(STAGES)).unwrap();
        let names: Vec<&str> = text
            .lines()
            .map(|l| l.split('\t').next().unwrap())
            .collect();
        assert_eq!(names, ["# test", "stage", "one", "two"]);
    }

    /// A stage that ran in a child process has no peak here: the figure of this process says
    /// nothing of the child's memory.
    #[test]
    fn a_stage_run_in_a_child_has_no_peak_memory() {
        let dir = tempfile::tempdir().unwrap();
        let mut stages = Stages::new(dir.path(), "test");
        stages.begin("here");
        stages.end();
        stages.begin("in a child");
        stages.end_of_child();
        let text = std::fs::read_to_string(dir.path().join(STAGES)).unwrap();
        let peak = |name: &str| {
            let line = text.lines().find(|l| l.starts_with(name)).unwrap();
            line.split('\t').nth(2).unwrap().to_string()
        };
        assert_eq!(peak("in a child"), "-");
        #[cfg(target_os = "linux")]
        assert!(peak("here").parse::<u64>().is_ok(), "{text}");
    }

    #[test]
    fn cuda_visible_devices_and_lpt_sharding() {
        assert!(parse_cuda_visible_devices("").is_empty());
        assert!(parse_cuda_visible_devices("-1").is_empty());
        assert!(parse_cuda_visible_devices("none").is_empty());
        assert_eq!(parse_cuda_visible_devices("1"), vec!["1"]);
        assert_eq!(parse_cuda_visible_devices("0, 2, 3"), vec!["0", "2", "3"]);
        assert_eq!(parse_cuda_visible_devices("0,2,-1,1"), vec!["0", "2"]);

        let cards = |n: usize| -> Vec<String> { (0..n).map(|i| i.to_string()).collect() };
        assert!(group_gpu_cards(&[], MAX_CARDS_PER_WORKER, 10).is_empty());
        // 1..=4 cards stay in a single process (1 group).
        for n in 1..=4 {
            assert_eq!(
                group_gpu_cards(&cards(n), MAX_CARDS_PER_WORKER, 10),
                vec![cards(n)]
            );
        }
        // 8 cards split into two contiguous 4-card groups (0..4 and 4..8).
        assert_eq!(
            group_gpu_cards(&cards(8), MAX_CARDS_PER_WORKER, 25),
            vec![vec!["0", "1", "2", "3"], vec!["4", "5", "6", "7"],]
        );
        // Only 1 pending leaf on 8 cards: single group (no child workers spawned).
        assert_eq!(
            group_gpu_cards(&cards(8), MAX_CARDS_PER_WORKER, 1),
            vec![cards(8)]
        );
        // Non-multiples of 4 split into balanced groups of <= 4 cards: 5 -> 3+2, 6 -> 3+3, 7 -> 4+3.
        assert_eq!(
            group_gpu_cards(&cards(5), MAX_CARDS_PER_WORKER, 10),
            vec![vec!["0", "1", "2"], vec!["3", "4"]]
        );
        assert_eq!(
            group_gpu_cards(&cards(6), MAX_CARDS_PER_WORKER, 10),
            vec![vec!["0", "1", "2"], vec!["3", "4", "5"]]
        );
        assert_eq!(
            group_gpu_cards(&cards(7), MAX_CARDS_PER_WORKER, 10),
            vec![vec!["0", "1", "2", "3"], vec!["4", "5", "6"]]
        );
        // More cards than `max_workers * 4` (e.g. 12 cards, 2 pending leaves) never exceed 4 cards/worker.
        assert_eq!(
            group_gpu_cards(&cards(12), MAX_CARDS_PER_WORKER, 2),
            vec![vec!["0", "1", "2", "3"], vec!["4", "5", "6", "7"],]
        );

        let shards = shard_leaves_lpt(vec![(1, 100), (2, 80), (3, 70), (4, 60), (5, 50)], 2);
        assert_eq!(shards.len(), 2);
        let mut flat: Vec<usize> = shards.iter().flatten().copied().collect();
        flat.sort_unstable();
        assert_eq!(flat, vec![1, 2, 3, 4, 5]);
        for s in &shards {
            assert!(s.windows(2).all(|w| w[0] < w[1]));
        }
        assert_eq!(shard_leaves_lpt(vec![(1, 10), (2, 20)], 4).len(), 2);

        // Weighted LPT across asymmetric card groups (e.g. 5 cards -> [3, 2]) gives 3 of 5 equal
        // leaves to the 3-card group and 2 of 5 to the 2-card group.
        let unequal = shard_leaves_by_cards(
            vec![(1, 100), (2, 100), (3, 100), (4, 100), (5, 100)],
            &[3, 2],
        );
        assert_eq!(unequal.len(), 2);
        assert_eq!(unequal[0].0, 0);
        assert_eq!(unequal[0].1.len(), 3);
        assert_eq!(unequal[1].0, 1);
        assert_eq!(unequal[1].1.len(), 2);
    }

    /// What the child that learns the cards' tier is started with: the settings of the leaf
    /// prover, and, as every child, the id of the process that starts it.
    /// `tests/child_parent.rs` runs the child itself.
    #[test]
    fn the_tier_of_the_cards_is_asked_of_a_child_of_this_process() {
        let started = |concurrency: usize, emulation_workers: usize| {
            let settings = Settings {
                chunk_log2: 22,
                concurrency: NonZeroUsize::new(concurrency),
                emulation_workers: NonZeroUsize::new(emulation_workers),
                uncounted: false,
                unchecked: Unchecked::default(),
            };
            let child = tier_child(Path::new("pico-lean"), &settings);
            let args: Vec<String> = child
                .get_args()
                .map(|a| a.to_string_lossy().into_owned())
                .collect();
            let set: Vec<(String, Option<String>)> = child
                .get_envs()
                .map(|(k, v)| {
                    let value = v.map(|v| v.to_string_lossy().into_owned());
                    (k.to_string_lossy().into_owned(), value)
                })
                .collect();
            (args, set)
        };
        let id = (
            crate::precheck::PARENT_VAR.to_string(),
            Some(std::process::id().to_string()),
        );
        // A setting left to Pico is not named.
        let args = |args: &[&str]| args.iter().map(|a| a.to_string()).collect::<Vec<_>>();
        let none = args(&["__card-tier", "22"]);
        assert_eq!(started(0, 0), (none, vec![id.clone()]));
        let both = args(&[
            "__card-tier",
            "22",
            "--concurrency",
            "2",
            "--emulation-workers",
            "3",
        ]);
        assert_eq!(started(2, 3), (both, vec![id]));
    }

    /// The tier is what the child prints after its mark, in GB, wherever that line stands
    /// among what a prover prints. Anything else, and a child that fails, is an error and no
    /// tier: nothing is guessed.
    #[test]
    fn the_tier_is_read_from_what_the_child_prints() {
        use GpuMemoryTier::{Tier24GB, Tier32GB};
        // What a `cuda` build prints to standard output while it makes a prover.
        const CPU: &str = "Check CPU DATA STRUCT";
        const GPU: &str = "Check GPU DATA STRUCT (OSS)";
        const OSS: &str = "OSS layout check passed: scalar widths and kb31_t verified.";
        let answer = |gb: u64| format!("{CARD_TIER_MARK}{gb}");
        // Those three lines before the answer.
        let before = [CPU, GPU, OSS, &answer(32)].join("\n") + "\n";
        assert_eq!(tier_in(&before), Some(Tier32GB));
        // One of them after it, as a buffer written out when the process ends.
        let after = [CPU, GPU, &answer(24), OSS].join("\n") + "\n";
        assert_eq!(tier_in(&after), Some(Tier24GB));
        // A line that was not ended before the answer was written.
        assert_eq!(tier_in(&format!("{CPU}{}\n", answer(32))), Some(Tier32GB));
        // Two answers: the last.
        let twice = [answer(24), answer(32)].join("\n");
        assert_eq!(tier_in(&twice), Some(Tier32GB));
        // No marked line, though a number is there; a tier nobody knows; nothing at all.
        assert_eq!(tier_in(&[CPU, GPU, OSS, "32"].join("\n")), None);
        assert_eq!(tier_in(&answer(48)), None);
        assert_eq!(tier_in(&format!("{CARD_TIER_MARK}\n32\n")), None);
        assert_eq!(tier_in(""), None);

        // The same through a child. Everything it says, on either output, is in the private
        // log afterwards.
        let dir = tempfile::tempdir().unwrap();
        let log = dir.path().join(TIER_LOG);
        let sh = |script: &str| {
            let mut child = crate::precheck::child_of_this_process(Path::new("sh"));
            child.args(["-c", script]);
            child
        };
        let says = |lines: &[&str]| {
            let echo: Vec<String> = lines.iter().map(|l| format!("echo '{l}'")).collect();
            echo.join("; ")
        };
        let prover = says(&[CPU, GPU, OSS, &answer(32)]) + "; echo keygen >&2";
        assert_eq!(tier_from(sh(&prover), &log).unwrap(), Tier32GB);
        let logged = std::fs::read_to_string(&log).unwrap();
        for line in [CPU, GPU, OSS, &answer(32), "keygen"] {
            assert!(logged.lines().any(|l| l == line), "{line}: {logged}");
        }
        let late = says(&[CPU, &answer(24), OSS]);
        assert_eq!(tier_from(sh(&late), &log).unwrap(), Tier24GB);
        for script in [says(&[CPU, GPU, OSS]), "echo 32".into(), "true".into()] {
            let e = tier_from(sh(&script), &log).unwrap_err().to_string();
            assert!(e.contains("printed no tier"), "{script}: {e}");
            assert!(e.contains(TIER_LOG) && e.contains("(private)"), "{e}");
        }
        // A child that fails, as one that cannot set up its prover: the error names the log,
        // whatever the child printed before it failed.
        let failing = says(&[&answer(32)]) + "; echo no memory >&2; exit 3";
        let e = tier_from(sh(&failing), &log).unwrap_err().to_string();
        assert!(e.contains("failed (exit status: 3); details in"), "{e}");
        assert!(e.contains(TIER_LOG) && e.contains("(private)"), "{e}");
        // One that says why: the error has the reason, and is of its kind.
        let failing = says(&["error: a card ran out of memory: twiddles", OSS]) + "; exit 1";
        let e = tier_from(sh(&failing), &log).unwrap_err();
        assert_eq!(crate::advice::kind_of(&e), crate::advice::Kind::CardMemory);
        let e = e.to_string();
        assert!(
            e.contains("(exit status: 1): error: a card ran out of memory: twiddles; details in"),
            "{e}"
        );
        // A child that ended because its parent was gone: a failure of the tool.
        let e = tier_from(sh("exit 77"), &log).unwrap_err();
        assert_eq!(crate::advice::kind_of(&e), crate::advice::Kind::Other);
        assert!(e.to_string().contains("did not run"), "{e}");
    }

    /// The reason the parent gives for a worker that failed is the cause the worker named,
    /// not whatever it wrote last.
    #[test]
    fn a_failed_worker_is_reported_with_the_cause_it_named() {
        let why = |lines: &[&str]| {
            let mut said = WorkerSaid::default();
            for line in lines {
                said.line(line);
            }
            said.why()
        };
        // A refusal: the worker's `error:` line, not the advice that follows it.
        assert_eq!(
            why(&[
                "leaf 2 of 4: proving",
                "error: leaf 2 of 4 is not proved: it has no count",
                "guide: PROVING.md, section 6",
            ])
            .as_deref(),
            Some("error: leaf 2 of 4 is not proved: it has no count")
        );
        // A panic: where it was and what it said, not the note that ends the output.
        assert_eq!(
            why(&[
                "keygen for the leaf program (whitelist mode)",
                "thread 'main' (41) panicked at src/twiddles.rs:9:5:",
                "failed to initialize the device: out of memory",
                "note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace",
            ])
            .as_deref(),
            Some(
                "thread 'main' (41) panicked at src/twiddles.rs:9:5: failed to initialize the \
                 device: out of memory"
            )
        );
        // Neither: the last line it wrote. Nothing written: no reason.
        assert_eq!(
            why(&["keygen for the leaf program", "", "Killed"]).as_deref(),
            Some("Killed")
        );
        assert_eq!(why(&[]), None);
        assert_eq!(why(&["", "  "]), None);
    }

    /// The child is started once in a process: its answer is remembered, and a failure is
    /// not.
    #[test]
    fn the_tier_of_the_cards_is_asked_once_in_a_process() {
        use GpuMemoryTier::{Tier24GB, Tier32GB};
        let asked = AskedOnce(OnceLock::new());
        let mut times = 0;
        let failed = asked.get_or_ask(|| {
            times += 1;
            Err(anyhow!("no card"))
        });
        assert!(failed.is_err());
        let first = asked.get_or_ask(|| {
            times += 1;
            Ok(Tier24GB)
        });
        assert_eq!(first.unwrap(), Tier24GB);
        // Not asked again, whatever a second asking would say.
        let again = asked.get_or_ask(|| {
            times += 1;
            Ok(Tier32GB)
        });
        assert_eq!(again.unwrap(), Tier24GB);
        assert_eq!(times, 2);
    }

    /// The worker of a card is started as every child of `pico-lean` is: with the id of the
    /// process that starts it, which it ends with. `tests/child_parent.rs` runs the worker
    /// itself.
    #[test]
    fn the_worker_of_a_card_is_a_child_of_this_process() {
        let settings = Settings {
            chunk_log2: 22,
            concurrency: NonZeroUsize::new(2),
            emulation_workers: NonZeroUsize::new(3),
            uncounted: true,
            unchecked: Unchecked::default(),
        };
        // What a worker is started with, by a process that holds the output directory alone
        // or does not: its arguments and the variables set for it.
        let started = |settings: Settings, holds_out_alone: bool| {
            let worker = card_worker(
                Path::new("pico-lean"),
                Path::new("out"),
                "0,1,2,3",
                &[2, 5],
                &settings,
                4,
                holds_out_alone,
            );
            let args: Vec<String> = worker
                .get_args()
                .map(|a| a.to_string_lossy().into_owned())
                .collect();
            // Each variable the command sets, with its value, or takes out (`None`).
            let mut set: Vec<(String, Option<String>)> = worker
                .get_envs()
                .map(|(k, v)| {
                    let value = v.map(|v| v.to_string_lossy().into_owned());
                    (k.to_string_lossy().into_owned(), value)
                })
                .collect();
            set.sort();
            (args, set)
        };
        let word = crate::exclusive::HELD_FOR_WORKERS_VAR.to_string();
        let (args, set) = started(settings, false);
        // On the card in a build that has cards; as the build proves in any other.
        let mut expected = vec!["prove-leaf", "out"];
        if cfg!(feature = "cuda") {
            expected.push("--gpu");
        }
        expected.extend([
            "--chunk-size-log2",
            "22",
            "--concurrency",
            "2",
            "--threads",
            "4",
        ]);
        expected.extend(["--emulation-workers", "3", "--uncounted"]);
        expected.extend(["--leaf", "2", "--leaf", "5"]);
        assert_eq!(args, expected);
        let one = Some("1".to_string());
        let child = |told: Option<String>| {
            let mut set = vec![
                (
                    "CUDA_VISIBLE_DEVICES".to_string(),
                    Some("0,1,2,3".to_string()),
                ),
                (LEAF_WORKER_ENV.to_string(), one.clone()),
                (
                    crate::precheck::PARENT_VAR.to_string(),
                    Some(std::process::id().to_string()),
                ),
                (word.clone(), told),
            ];
            set.sort();
            set
        };
        // A process that shares its output directory, as `prove-leaf` does, has no word to
        // give, and passes none on that it may have inherited.
        assert_eq!(set, child(None));
        // A process that holds the output directory alone, as `prove` does, says so to its
        // worker, which then works under that lock (`exclusive::for_worker`). Nothing else
        // differs.
        let (same, told) = started(settings, true);
        assert_eq!(same, args);
        assert_eq!(told, child(one.clone()));
        // A concurrency nobody chose is not named: the worker leaves it to Pico as well.
        let unset = Settings {
            concurrency: None,
            ..settings
        };
        let at = args.iter().position(|a| a == "--concurrency").unwrap();
        let rest = [&args[..at], &args[at + 2..]].concat();
        assert_eq!(started(unset, false).0, rest);

        // Streaming GPU worker (`__prove-leaf-stream`) carries the same parent id, lock word and
        // device isolation, plus its bounded worker index.
        let stream = stream_card_worker(
            Path::new("pico-lean"),
            Path::new("out"),
            "0,1,2,3",
            1,
            &settings,
            6,
            true,
        );
        let stream_args: Vec<String> = stream
            .get_args()
            .map(|a| a.to_string_lossy().into_owned())
            .collect();
        let mut expected_stream = vec!["__prove-leaf-stream", "out", "--worker-index", "1"];
        if cfg!(feature = "cuda") {
            expected_stream.push("--gpu");
        }
        expected_stream.extend([
            "--chunk-size-log2",
            "22",
            "--concurrency",
            "2",
            "--threads",
            "6",
            "--emulation-workers",
            "3",
        ]);
        assert_eq!(stream_args, expected_stream);
        let mut stream_envs: Vec<(String, Option<String>)> = stream
            .get_envs()
            .map(|(k, v)| {
                (
                    k.to_string_lossy().into_owned(),
                    v.map(|v| v.to_string_lossy().into_owned()),
                )
            })
            .collect();
        stream_envs.sort();
        assert_eq!(stream_envs, child(one.clone()));
    }

    #[test]
    fn a_leaf_is_named_by_its_number_in_the_plan_as_it_stands() {
        let mut st = StreamState {
            plan: leaf_names([0..4, 4..9, 9..12].iter()),
            ..StreamState::default()
        };
        assert_eq!(st.plan[1], "leaf-000004-000009");
        assert_eq!(st.label("leaf-000009-000012"), "leaf 3 of 3");
        // The second leaf is cut in two: the one after it moves.
        st.plan = leaf_names([0..4, 4..6, 6..9, 9..12].iter());
        assert_eq!(st.label("leaf-000009-000012"), "leaf 4 of 4");
        assert_eq!(st.label("leaf-000000-000004"), "leaf 1 of 4");
        // A leaf that is not in the plan has no number, and its units are not shown.
        assert_eq!(st.label("leaf-000004-000009"), "a leaf");
    }

    #[test]
    fn a_worker_that_is_done_says_of_which_leaf_and_what_it_proved() {
        let name = "leaf-000004-000009";
        let said = |rest: &str| format!("{STREAM_DONE_MARK}{name}{rest}");
        assert_eq!(
            done_with(&said("\tproved in 9 s\n"), name),
            Some("proved in 9 s")
        );
        assert_eq!(done_with(&said("\n"), name), Some(""));
        assert_eq!(done_with(&said("0"), name), None);
        assert_eq!(done_with(&said(""), "leaf-000000-000004"), None);
        assert_eq!(
            done_with(&format!("{STREAM_STARTED_MARK}{name}"), name),
            None
        );
    }

    #[test]
    fn queued_leaves_pop_in_dynamic_lpt_order_with_fifo_tie_break() {
        let mut heap = std::collections::BinaryHeap::new();
        heap.push(QueuedLeaf {
            cycles: 100,
            seq: 0,
            leaf_name: "leaf-000000-000001".into(),
            part_path: PathBuf::from("a.part"),
            final_path: PathBuf::from("a"),
        });
        heap.push(QueuedLeaf {
            cycles: 500,
            seq: 1,
            leaf_name: "leaf-000001-000002".into(),
            part_path: PathBuf::from("b.part"),
            final_path: PathBuf::from("b"),
        });
        heap.push(QueuedLeaf {
            cycles: 500,
            seq: 2,
            leaf_name: "leaf-000002-000003".into(),
            part_path: PathBuf::from("c.part"),
            final_path: PathBuf::from("c"),
        });
        assert_eq!(heap.pop().unwrap().leaf_name, "leaf-000001-000002");
        assert_eq!(heap.pop().unwrap().leaf_name, "leaf-000002-000003");
        assert_eq!(heap.pop().unwrap().leaf_name, "leaf-000000-000001");
    }
}
