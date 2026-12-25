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
    advice::card_memory,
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
    wrap: Option<wrap::Plan>,
    stage: &mut dyn FnMut(&'static str, String),
) -> Result<AggregatorProof> {
    prove_aggregator_inner(settings, request, leaf_roots, records, wrap, true, stage)
}

fn prove_aggregator_inner(
    settings: &Settings,
    request: &[u8],
    leaf_roots: &[Vec<u8>],
    records: &[Vec<u8>],
    wrap: Option<wrap::Plan>,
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

    let to = match &wrap {
        Some(wrap) => format!("to the bundle of the {} wrap", wrap.system().name()),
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
    fn advice(self, n: usize) -> String {
        let command = format!(
            "`pico-lean prove-leaf <OUT> --leaf {n} --execute-only{}`",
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
/// latches at its first reading: a prover it makes later, as `prove` makes the aggregator's
/// once its workers have ended, still sets that configuration from the cards.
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
        return Err(card_memory(anyhow!(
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
#[cfg(any(test, feature = "cuda"))]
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

/// Whether this process is the worker of one card: a `prove-leaf` that another `pico-lean`
/// started ([`card_worker`]).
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
/// already holds its proof is not proved again.
pub fn prove_leaves(
    checked: &Checked,
    dir: &Path,
    settings: &Settings,
    only: Option<&[usize]>,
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
    // - Under `prove` (`holds_out_alone == true`), even a single `1..=4`-GPU group
    //   (`min_groups = 1`) dispatches pending leaves to a child `prove-leaf` worker so child exit
    //   returns 100% of Pico's process-global `RESIDENT` GPU VRAM and pinned host memory to the OS
    //   before `splitprove::aggregate` initializes `Aggregator` in this process. When only 1 card
    //   group is formed, we skip `tier_of_the_cards` (`__card-tier`) so no throwaway `LeafProver`
    //   is constructed solely to weight multi-group shards.
    // - Under standalone `pico-lean prove-leaf` (`holds_out_alone == false`), this process exits
    //   immediately after proving leaves, so child workers are spawned only when sharding across
    //   2+ card groups (`min_groups = 2`).
    let holds_out_alone = crate::exclusive::holds_out_alone();
    let min_groups = if holds_out_alone { 1 } else { 2 };
    if !settings.unchecked.own && !is_card_worker() && dir.join(crate::split::PLAN).is_file() {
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
                                            Err(card_memory(anyhow!(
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
        let Some(_proving) = crate::exclusive::leaf_lock(&leaf_dir)? else {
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
        match leaf::count_before_proving(&leaf_dir, settings.chunk_log2, rows::LIMIT, tier) {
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
                let limitless =
                    || leaf::count_before_proving(&leaf_dir, settings.chunk_log2, u64::MAX, tier);
                let why = if e.downcast_ref::<leaf::TierMismatch>().is_some() {
                    NoCount::OtherTier(tier)
                } else if !leaf_dir.join(leaf::COUNT).is_file() {
                    NoCount::Missing
                } else if limitless().is_ok() {
                    NoCount::OverLimit
                } else {
                    NoCount::Stale
                };
                return Err(e).with_context(|| {
                    format!("leaf {n} of {parts} is not proved{}", why.advice(n))
                });
            }
        }
        leaf_prover(&mut prover, settings, term, &mut stages)?;
        let log = leaf_dir.join(LEAF_LOG);
        stages.begin(format!("leaf {n}"));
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
                "leaf {n} of {parts} (guest output in {}, private). The leaves proved so far \
                 are kept",
                log.display()
            )
        })
        .map_err(|e| crate::advice::Kind::GuestOrProver.naming(e, &log))?;
        let seconds = stages.end();
        ensure!(
            proof.committed == record,
            "leaf {n} committed another record than its native check returned"
        );
        crate::exclusive::write_whole(&path, &proof.root_envelope)?;
        term.line(&format!(
            "leaf {n} of {parts}: proved in {seconds:.0} s{}; kept in {}",
            proof
                .chunk_proofs
                .map_or(String::new(), |c| format!(", {c} chunk proof(s)")),
            path.display()
        ));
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

/// Prove the aggregator of a checked split over the leaf proofs kept under `dir`
/// (`private/split/`), read back from their files.
///
/// Before anything is proved, what the aggregator will claim is held against those files: a
/// missing, stale or foreign leaf proof is refused in seconds, by leaf and by file.
///
/// With `wrap` the proof is made to the bundle gnark wraps, and carries the wrap to its release.
pub fn aggregate(
    checked: &Checked,
    dir: &Path,
    settings: &Settings,
    faults: &RootFaults,
    term: &Terminal,
    wrap: Option<wrap::Plan>,
) -> Result<AggregatorProof> {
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
            Err(e) => return Err(e).with_context(|| format!("`{}`", path.display())),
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

#[cfg(test)]
mod tests {
    use super::*;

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
        let missing = NoCount::Missing.advice(3);
        assert!(missing.contains("--leaf 3 --execute-only"), "{missing}");
        assert!(missing.contains("--uncounted"), "{missing}");
        // A count on another input or at another chunk size: counting again helps, and
        // `--uncounted` would not be taken.
        let stale = NoCount::Stale.advice(3);
        assert!(stale.contains("--leaf 3 --execute-only"), "{stale}");
        assert!(!stale.contains("--uncounted"), "{stale}");
        // Over the limit: neither helps.
        assert_eq!(NoCount::OverLimit.advice(3), "");
        // Counted for other cards: counted again for these, and never proved uncounted.
        let tier = NoCount::OtherTier(GpuMemoryTier::Tier24GB).advice(3);
        assert!(tier.contains("--leaf 3 --execute-only"), "{tier}");
        assert!(tier.contains("PICO_GPU_MEM=24gb"), "{tier}");
        assert!(!tier.contains("--uncounted"), "{tier}");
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
    }
}
