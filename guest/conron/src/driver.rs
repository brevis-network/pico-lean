//! con-ron driven the tool's way: every record of the export goes into con-ron's environment
//! index without being checked, and con-ron's job is run for the private records and for the
//! `Quot` records.
//!
//! The stages are those of con-ron's own driver (`con_ron_core::driver::check_main`): reserved
//! names, built-in prelude, the export, preparation, pins, index, jobs. Two things differ from a
//! run of the con-ron binary:
//!
//! - **Jobs of public records are not run**, except those of `Quot` records. con-ron builds its
//!   index from the records alone (`stream_index::build_index`) and checks each record as an
//!   independent job against the records before it (`checker::run_job`). Any other public record
//!   is one whose job is skipped. A theorem enters the index with its type only, so a public
//!   theorem needs no proof. A `Quot` record carries a kind (type, constructor, lift, induction) by
//!   which con-ron chooses the constant to install; nanoda and the public-environment digest do
//!   not read it, so con-ron's own job holds every such record to con-ron's quotient at its kind.
//! - **The pin list is empty.** See [`GATED_NAMES`].

use con_ron_core::{
    arena::{
        checker,
        env::{i_declaration_names, read_name, IDeclaration},
        monad::AState,
        pins,
        store::PersTier,
        stream_index,
    },
    frontend::{nat_op_ground::DeclUsedConsts, prelude, prepare},
    kernel::{
        core_types::CheckError,
        env::CheckMode,
        name::{self, NameComponent},
        nat_op_pins::NatOpPinSet,
    },
};
use pico_lean_statement::DetSet;

use crate::frontend;

/// The declarations whose own job reads con-ron's pin list, and nothing else does.
///
/// The list (`kernel::pins_text`, about 45,800 records) holds, for several Lean toolchains, the
/// definitions and certificates con-ron accepts for these operations. `run_job` passes it down to
/// `check_decl`, where it reaches three loops and nothing else: `check_str_cert_loop` at the
/// declaration that stores `String`, `check_div_mod_pin_loop` at a definition named in
/// `nat_div_mod_names`, and `check_of_list_loop` at `String.ofList` and `Char.ofNat`. Each loop
/// accepts if some variant of the list passes and declines at the end of the list.
///
/// With an empty list a job at one of these names always refuses, and a job at any other name
/// does exactly what it does with the full list. So the empty list never turns a refusal into an
/// acceptance. Here these names are kernel-special names of the statement crate (`KERNEL_NAMES`),
/// which must be public, so in an accepted run their jobs are not run, with either list. Decoding
/// the full list would cost about 325M guest cycles, and con-ron's decoder recurses once per
/// record, which does not fit the guest's stack.
pub const GATED_NAMES: [&str; 11] = [
    "String",
    "String.ofList",
    "Char.ofNat",
    "Nat.div",
    "Nat.mod",
    "Nat.gcd",
    "Nat.land",
    "Nat.lor",
    "Nat.xor",
    "Nat.shiftLeft",
    "Nat.shiftRight",
];

/// What a run did.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct Outcome {
    /// Declaration records of the export.
    pub file_records: usize,
    /// Records whose job was run.
    pub checked: usize,
}

/// con-ron's text for a message. A code point that is no character is left out, which is why
/// [`key_of`] does not use this.
fn text(v: &[u32]) -> String {
    v.iter().filter_map(|&c| char::from_u32(c)).collect()
}

/// A con-ron error as a message: its kind, then con-ron's own text.
pub(crate) fn describe(stage: &str, e: &CheckError) -> String {
    let (kind, m) = match e {
        CheckError::NotImplemented(m) => ("declined", m),
        CheckError::Invalid(m) => ("rejected", m),
        CheckError::Internal(m) => ("internal error", m),
        CheckError::Native(m) => ("resource limit", m),
    };
    format!("{stage}: {kind}: {}", text(m))
}

/// The statement crate's structured name key (`canon::name_key`) of a con-ron name: per
/// component, root first, `1 ‖ u32 length ‖ UTF-8` or `2 ‖ u64`, big-endian. The key decides
/// whether a record is public or private, so two names never share one: a code point that is no
/// character is an error.
fn key_of(n: &name::Name) -> Result<Vec<u8>, String> {
    let mut out = Vec::new();
    // `component_list` gives the leaf first.
    for c in name::component_list(n, Vec::new()).iter().rev() {
        match c {
            NameComponent::Str(s) => {
                let s = s
                    .iter()
                    .map(|&c| char::from_u32(c))
                    .collect::<Option<String>>()
                    .ok_or("a name has a code point that is no character")?;
                out.push(1);
                out.extend_from_slice(&(s.len() as u32).to_be_bytes());
                out.extend_from_slice(s.as_bytes());
            }
            NameComponent::Num(i) => {
                out.push(2);
                out.extend_from_slice(&i.to_be_bytes());
            }
        }
    }
    Ok(out)
}

/// con-ron's state after its start-up stages, before any export is read.
struct Start {
    st: AState,
    pers: PersTier,
    prelude: prepare::PreludeIx,
}

fn start() -> Result<Start, String> {
    let mut st = AState::empty();
    let pers = PersTier::empty();
    pins::intern_reserved_pins(&pers, &mut st).map_err(|e| describe("reserved names", &e))?;
    let prelude = prelude::builtin_prelude_e(&pers, &mut st)
        .map_err(|(e, line)| format!("{} (line {line})", describe("built-in prelude", &e)))?;
    Ok(Start { st, pers, prelude })
}

/// The name keys a record declares.
fn record_keys(pers: &PersTier, st: &AState, d: &IDeclaration) -> Result<Vec<Vec<u8>>, String> {
    i_declaration_names(d)
        .iter()
        .map(|h| {
            read_name(pers, &st.store, h)
                .map_err(|e| describe("name", &e))
                .and_then(|n| key_of(&n))
        })
        .collect()
}

/// Everything from the parsed records to the jobs. `select` says whether the record at a
/// position of the prepared stream gets its job; it is asked before the index freezes the
/// store, so it can still read names. `on_job` receives each verdict and says whether to go on.
fn run(
    start: Start,
    decls: Vec<IDeclaration>,
    pin_sets: &Vec<NatOpPinSet>,
    mut select: impl FnMut(usize, &PersTier, &AState, &IDeclaration) -> Result<bool, String>,
    mut on_job: impl FnMut(usize, Result<(), String>) -> bool,
) -> Result<Outcome, String> {
    let Start {
        mut st,
        pers,
        prelude,
    } = start;
    let file_records = decls.len();
    let prepared = prepare::prepare_d(&pers, &mut st, prelude, decls, &DeclUsedConsts)
        .map_err(|e| describe("preparation", &e))?;
    let ipins = checker::intern_all_pins(&pers, &mut st, pin_sets, &pins::max_nat_size_default())
        .map_err(|e| describe("pins", &e))?;
    let ds = &prepared.decls;
    let mut selected = Vec::with_capacity(ds.len());
    for (k, d) in ds.iter().enumerate() {
        selected.push(select(k, &pers, &st, d)?);
    }
    let ix = stream_index::build_index(&pers, &mut st, stream_index::stream_index_empty(), ds, 0)
        .map_err(|(e, k)| format!("{} (record {k})", describe("index", &e)))?;
    let tier = checker::freeze_tier(&mut st.store, ix);
    let mut worker = checker::worker_state(&st.pins);
    let mode = CheckMode::Verified;
    let mut checked = 0;
    for k in (0..ds.len()).filter(|&k| selected[k]) {
        let verdict = checker::run_job(&tier, &mut worker, &mode, &ipins, None, ds, k as u64)
            .map_err(|(e, _)| describe("check", &e));
        checked += 1;
        if !on_job(k, verdict) {
            break;
        }
    }
    Ok(Outcome {
        file_records,
        checked,
    })
}

/// The guest's run: read the binary export, index every record, and run con-ron's job for every
/// private record and every `Quot` record.
///
/// The export's records must declare exactly the names in `public` and `private`, each once, and
/// a record must be private as a whole or not at all. `Err` on any refusal.
pub fn check_private(
    export_bin: &[u8],
    public: &DetSet<&[u8]>,
    private: &DetSet<&[u8]>,
) -> Result<Outcome, String> {
    let mut start = start()?;
    let decls = frontend::read_binary(&start.pers, &mut start.st, export_bin)?;

    // The two checkers read the export with two readers. Hold con-ron's reading to the names the
    // witness lists, which `check_export_binary` then holds to nanoda's reading. A private record
    // is found again after con-ron's preparation, which moves and copies records, by the handles
    // of the names it declares.
    let mut seen: DetSet<Vec<u8>> = DetSet::default();
    let mut private_handles: DetSet<u32> = DetSet::default();
    for d in &decls {
        let keys = record_keys(&start.pers, &start.st, d)?;
        let in_private = keys
            .iter()
            .filter(|k| private.contains(k.as_slice()))
            .count();
        if in_private != 0 && in_private != keys.len() {
            return Err("a record is partly private".into());
        }
        if in_private != 0 {
            private_handles.extend(i_declaration_names(d).iter().map(|h| h.word));
        }
        for k in keys {
            if !private.contains(k.as_slice()) && !public.contains(k.as_slice()) {
                return Err("the export declares a name the witness does not list".into());
            }
            if !seen.insert(k) {
                return Err("the export declares a name twice".into());
            }
        }
    }
    if seen.len() != public.len() + private.len() {
        return Err("the witness lists a name the export does not declare".into());
    }

    let mut with_job: DetSet<u32> = DetSet::default();
    let mut failure = None;
    let outcome = run(
        start,
        decls,
        &Vec::new(),
        |_, _, _, d| {
            let names = i_declaration_names(d);
            let private = names.iter().any(|h| private_handles.contains(&h.word));
            if private {
                with_job.extend(names.iter().map(|h| h.word));
            }
            // A `Quot` record gets its job whether it is private or not; see the module note.
            Ok(private || matches!(d, IDeclaration::QuotDecl(..)))
        },
        |k, verdict| match verdict {
            Ok(()) => true,
            Err(e) => {
                failure = Some(format!("{e} (record {k})"));
                false
            }
        },
    )?;
    if let Some(e) = failure {
        return Err(e);
    }
    // Acceptance must mean that every private name was declared by a record whose job ran.
    if !private_handles.iter().all(|h| with_job.contains(h)) {
        return Err("a private record was lost in con-ron's preparation".into());
    }
    Ok(outcome)
}

/// Host-side runs for tests and measurements: every record's job, with its verdict.
#[cfg(feature = "host")]
pub mod host {
    use super::*;
    use con_ron_core::{
        arena::{
            core as arena_core,
            env::{IConstantInfo, IConstantVal, IRecRuleFire},
        },
        frontend::export_c,
        kernel::{
            env::{QuotKind, ReducibilityHint},
            pins_decode,
        },
    };
    use pico_lean_statement::DetMap;

    /// Which reader takes the export.
    #[derive(Debug, Clone, Copy)]
    pub enum Input<'a> {
        /// con-ron's own NDJSON parser.
        Ndjson(&'a [u8]),
        /// This crate's reader of the binary export.
        Binary(&'a [u8]),
    }

    /// Which pin list the jobs get.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub enum PinList {
        /// What the guest uses.
        Empty,
        /// con-ron's embedded list. Its decoder recurses once per record: call this on a thread
        /// with at least 64 MiB of stack.
        Embedded,
    }

    /// One record's verdict.
    #[derive(Debug, Clone, PartialEq, Eq)]
    pub struct Verdict {
        /// The first name the record declares.
        pub name: String,
        /// Whether the record declares a name of [`GATED_NAMES`].
        pub gated: bool,
        /// The job's result.
        pub result: Result<(), String>,
    }

    impl Verdict {
        /// Whether con-ron declined the record ("not implemented"), as opposed to rejecting it.
        pub fn declined(&self) -> bool {
            matches!(&self.result, Err(m) if m.starts_with("check: declined: "))
        }
    }

    /// Run the job of every record of the prepared stream and return every verdict. `Err` if the
    /// export cannot be read at all.
    pub fn check_records(
        input: Input<'_>,
        pin_list: PinList,
    ) -> Result<(Outcome, Vec<Verdict>), String> {
        let mut start = start()?;
        let decls = read(&mut start, input)?;
        let pin_sets = match pin_list {
            PinList::Empty => Vec::new(),
            PinList::Embedded => {
                pins_decode::decode_embedded().map_err(|e| describe("pin list", &e))?
            }
        };
        let gated: DetSet<Vec<u8>> = GATED_NAMES
            .iter()
            .map(|s| pico_lean_statement::name_key_of_str(s))
            .collect();
        let mut records: DetMap<usize, (String, bool)> = DetMap::default();
        let mut results = Vec::new();
        let outcome = run(
            start,
            decls,
            &pin_sets,
            |k, pers, st, d| {
                let keys = record_keys(pers, st, d)?;
                let is_gated = keys.iter().any(|k| gated.contains(k));
                records.insert(k, (display(&keys[0]), is_gated));
                Ok(true)
            },
            |k, result| {
                results.push((k, result));
                true
            },
        )?;
        let verdicts = results
            .into_iter()
            .map(|(k, result)| {
                let (name, gated) = records[&k].clone();
                Verdict {
                    name,
                    gated,
                    result,
                }
            })
            .collect();
        Ok((outcome, verdicts))
    }

    /// The export's declaration records, in file order, through one of the two readers.
    fn read(start: &mut Start, input: Input<'_>) -> Result<Vec<IDeclaration>, String> {
        match input {
            Input::Binary(b) => frontend::read_binary(&start.pers, &mut start.st, b),
            Input::Ndjson(b) => export_c::parse_bytes(&start.pers, &mut start.st, b)
                .map(|r| r.decls)
                .map_err(|(e, line)| format!("{} (line {line})", describe("parse", &e))),
        }
    }

    /// What a reader made of an export: every field of every declaration record, as numbers
    /// (handles by their words, counts and flags as they are), or the reader's error.
    pub type Records = Result<Vec<Vec<u64>>, String>;

    /// The NDJSON export read by con-ron's parser and the binary export read by this crate's
    /// reader, both into one store. The store interns names, levels, literals and expressions:
    /// the same content gets the same handle and other content another one. So the two results
    /// are equal exactly when the two readers read the same records.
    pub fn read_both(ndjson: &[u8], binary: &[u8]) -> Result<(Records, Records), String> {
        let mut start = start()?;
        let mut records = |input| {
            read(&mut start, input).map(|decls| decls.iter().map(fields).collect::<Vec<_>>())
        };
        let from_ndjson = records(Input::Ndjson(ndjson));
        let from_binary = records(Input::Binary(binary));
        Ok((from_ndjson, from_binary))
    }

    fn fields(d: &IDeclaration) -> Vec<u64> {
        fn cv(out: &mut Vec<u64>, c: &IConstantVal) {
            out.push(c.name.word as u64);
            out.push(c.level_params.len() as u64);
            out.extend(c.level_params.iter().map(|n| n.word as u64));
            out.push(c.ty.word as u64);
        }
        fn hint(out: &mut Vec<u64>, h: &ReducibilityHint) {
            match h {
                ReducibilityHint::Opaque => out.push(0),
                ReducibilityHint::Abbrev => out.push(1),
                ReducibilityHint::Regular(height) => out.extend([2, *height]),
            }
        }
        fn names(out: &mut Vec<u64>, v: &[con_ron_core::arena::handle::NIdx]) {
            out.push(v.len() as u64);
            out.extend(v.iter().map(|n| n.word as u64));
        }
        let mut out = Vec::new();
        match d {
            IDeclaration::AxiomDecl(c) => {
                out.push(0);
                cv(&mut out, c);
            }
            IDeclaration::DefnDecl(c, value, h) => {
                out.push(1);
                cv(&mut out, c);
                out.push(value.word as u64);
                hint(&mut out, h);
            }
            IDeclaration::ThmDecl(c, value) => {
                out.push(2);
                cv(&mut out, c);
                out.push(value.word as u64);
            }
            IDeclaration::OpaqueDecl(c, value) => {
                out.push(3);
                cv(&mut out, c);
                out.push(value.word as u64);
            }
            IDeclaration::QuotDecl(kind, c) => {
                out.push(4);
                out.push(match kind {
                    QuotKind::Type => 0,
                    QuotKind::Ctor => 1,
                    QuotKind::Lift => 2,
                    QuotKind::Ind => 3,
                    QuotKind::Sound => 4,
                });
                cv(&mut out, c);
            }
            IDeclaration::IndDecl(infos, n) => {
                out.extend([5, *n, infos.len() as u64]);
                for info in infos {
                    match info {
                        IConstantInfo::AxiomInfo(c) => {
                            out.push(0);
                            cv(&mut out, c);
                        }
                        IConstantInfo::DefnInfo(c, value, h) => {
                            out.push(1);
                            cv(&mut out, c);
                            out.push(value.word as u64);
                            hint(&mut out, h);
                        }
                        IConstantInfo::ThmInfo(c) => {
                            out.push(2);
                            cv(&mut out, c);
                        }
                        IConstantInfo::IndInfo(c, caps) => {
                            out.push(3);
                            cv(&mut out, c);
                            out.extend([caps.eta as u64, caps.nparams, caps.n_idx]);
                            names(&mut out, &caps.all);
                            names(&mut out, &caps.ctors);
                            out.extend([caps.never_zero as u64, caps.flags.is_some() as u64]);
                        }
                        IConstantInfo::CtorInfo(c, a, b, induct) => {
                            out.push(4);
                            cv(&mut out, c);
                            out.extend([*a, *b, induct.word as u64]);
                        }
                        IConstantInfo::RecInfo(c, a, b, k, rules) => {
                            out.push(5);
                            cv(&mut out, c);
                            out.extend([*a, *b, *k as u64, rules.len() as u64]);
                            for r in rules {
                                out.extend([r.ctor.word as u64, r.nfields, r.rhs.word as u64]);
                                match &r.fire {
                                    IRecRuleFire::Plain => out.push(0),
                                    IRecRuleFire::Nested(levels, pins) => {
                                        out.extend([1, levels.len() as u64, pins.len() as u64]);
                                        out.extend(levels.iter().map(|l| l.word as u64));
                                        out.extend(pins.iter().map(|e| e.word as u64));
                                    }
                                    IRecRuleFire::Levels(levels) => {
                                        out.extend([2, levels.len() as u64]);
                                        out.extend(levels.iter().map(|l| l.word as u64));
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        out
    }

    /// The names at which con-ron itself gates a job on the pin list, as dotted text: the name
    /// that stores `String` (`pins::pin_string`), `core::nat_div_mod_names` and
    /// `core::of_list_gate_names`. [`GATED_NAMES`] must be this list.
    pub fn conron_gated_names() -> Result<Vec<String>, String> {
        let Start { mut st, pers, .. } = start()?;
        let err = |e: CheckError| describe("pins", &e);
        let mut handles = vec![pins::pin_string(&st).map_err(err)?];
        handles.extend(arena_core::nat_div_mod_names(&mut st).map_err(err)?);
        handles.extend(arena_core::of_list_gate_names(&st).map_err(err)?);
        handles
            .iter()
            .map(|h| {
                read_name(&pers, &st.store, h)
                    .map_err(|e| describe("name", &e))
                    .and_then(|n| key_of(&n))
                    .map(|k| display(&k))
            })
            .collect()
    }

    /// A structured name key as dotted text, for reports only.
    fn display(key: &[u8]) -> String {
        let mut out = Vec::new();
        let mut i = 0;
        while i < key.len() {
            match key[i] {
                1 => {
                    let n = u32::from_be_bytes(key[i + 1..i + 5].try_into().unwrap()) as usize;
                    out.push(String::from_utf8_lossy(&key[i + 5..i + 5 + n]).into_owned());
                    i += 5 + n;
                }
                _ => {
                    out.push(u64::from_be_bytes(key[i + 1..i + 9].try_into().unwrap()).to_string());
                    i += 9;
                }
            }
        }
        out.join(".")
    }

    /// The empty pin list is a pin list con-ron's own decoder produces: the text with a header
    /// and a footer and no record between them decodes to it.
    pub fn empty_pin_text_decodes_to_the_empty_list() -> bool {
        let mut text = pins_decode::pins_header();
        text.extend_from_slice(b"end 0\n");
        matches!(pins_decode::decode(&text), Ok(sets) if sets.is_empty())
    }
}
