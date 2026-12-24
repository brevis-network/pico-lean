use crate::env::{
    ConstructorData, Declar, DeclarInfo, DeclarTable, InductiveData, Notation, RecursorData,
    ReducibilityHint,
};
use crate::expr::{BinderStyle, Expr, SubExprFlags};
use crate::hash64;
use crate::level::Level;
use crate::name::Name;
use crate::util::{
    new_fx_hash_map, new_fx_hash_set, BigUintPtr, Config, DagCapacities, DagMarker, ExprPtr, FxHashMap, FxHashSet,
    LeanDag, LevelPtr, LevelsPtr, NamePtr, StringPtr,
};
use num_bigint::BigUint;
use serde::{ Deserialize, Deserializer };
use serde::de::{Error as DeError, Visitor};
use std::error::Error;
use std::io::BufRead;
use std::sync::Arc;
use std::borrow::Cow;
use std::fmt;

fn check_semver<'a>(meta: &FileMeta<'a>) -> Result<(), Box<dyn Error>> {
    const MIN_SEMVER : semver::Version = semver::Version::new(3, 1, 0);
    const MAX_SEMVER : semver::Version = semver::Version::new(3, 2, 0);
    let export_file_semver = semver::Version::parse(&meta.format.version)?;
    if export_file_semver < MIN_SEMVER {
        return Err(Box::from(format!(
            "export format version is less than the minimum supported version. Found {}, but min supported is {}",
            export_file_semver, MIN_SEMVER
        )))
    } else if export_file_semver >= MAX_SEMVER {
        return Err(Box::from(format!(
            "export format version is greater than the maximum supported version. Found {}, but max (exclusive) supported is {}",
            export_file_semver, MAX_SEMVER
        )))
    } else {
        Ok(())
    }
}

pub struct Parser<'a, R: BufRead> {
    buf_reader: R,
    line_num: usize,
    dag: LeanDag<'a>,
    declars: DeclarTable<'a>,
    notations: FxHashMap<NamePtr<'a>, Notation<'a>>,
    config: Config,
    /// Tracks axiom names that were found in the export file, but not white-listed,
    /// for use when `unpermitted_axiom_hard_error: false`
    skipped: Vec<String>,
    mutual_block_sizes: FxHashMap<NamePtr<'a>, (usize, usize)>,
    levels_buf: Vec<LevelPtr<'a>>,
    /// Per-`LevelPtr::idx()` cached `has_param` bit (slot 0 = `Level::Zero` -> `false`).
    level_has_param_flags: Vec<bool>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Deserialize)]
struct LeanMeta<'a> {
    version: Cow<'a, str>,
    githash: Cow<'a, str>
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Deserialize)]
struct ExporterMeta<'a> {
    name: Cow<'a, str>,
    version: Cow<'a, str>
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Deserialize)]
struct FormatMeta<'a> {
    version: Cow<'a, str>
}

#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
struct FileMeta<'a> {
    lean: LeanMeta<'a>,
    exporter: ExporterMeta<'a>,
    format: FormatMeta<'a>
}

#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
enum BackRef {
    #[serde(alias = "in")]
    In(u32),
    #[serde(alias = "il")]
    Il(u32),
    #[serde(alias = "ie")]
    Ie(u32),
}

impl BackRef {
    fn assert_in(self, (idx, inserted): (usize, bool)) {
        if !inserted {
            eprintln!("Attempted to insert duplicate Name; not supported by this checker");
            std::process::exit(2);
        }
        let lhs = u32::try_from(idx).unwrap();
        if self != BackRef::In(lhs) {
            eprintln!(
                "Declined: Name back-reference mismatch, expected {:?}, found {:?}. Back-refs must be continuous.",
                BackRef::In(lhs),
                self
            );
            std::process::exit(2);
        }
    }

    fn assert_il(self, (idx, inserted): (usize, bool)) {
        if !inserted {
            eprintln!("Attempted to insert duplicate Level; not supported by this checker");
            std::process::exit(2);
        }
        let lhs = u32::try_from(idx).unwrap();
        if self != BackRef::Il(lhs) {
            eprintln!(
                "Declined: Level back-reference mismatch, expected {:?}, found {:?}. Back-refs must be continuous.",
                BackRef::Il(lhs),
                self
            );
            std::process::exit(2);
        }
    }

    fn assert_ie(self, (idx, inserted): (usize, bool)) {
        if !inserted {
            eprintln!("Attempted to insert duplicate Expr; not supported by this checker");
            std::process::exit(2);
        }
        let lhs = u32::try_from(idx).unwrap();
        if self != BackRef::Ie(lhs) {
            eprintln!(
                "Declined: Expr back-reference mismatch, expected {:?}, found {:?}. Back-refs must be continuous.",
                BackRef::Ie(lhs),
                self
            );
            std::process::exit(2);
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
struct ExportJsonObject<'a> {
    #[serde(flatten)]
    val: ExportJsonVal<'a>,
    #[serde(flatten)]
    i: Option<BackRef>
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Deserialize)]
enum DefinitionSafety {
    #[serde(rename = "unsafe")]
    Unsafe,
    #[serde(rename = "safe")]
    Safe,
    #[serde(rename = "partial")]
    Partial,
}

#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
enum QuotKind {
    #[serde(rename = "type")]
    Ty,
    #[serde(rename = "ctor")]
    Ctor,
    #[serde(rename = "lift")]
    Lift,
    #[serde(rename = "ind")]
    Ind,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Deserialize)]
struct RecursorRule {
    ctor: u32,
    nfields: u16,
    rhs: u32,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Deserialize)]
struct IndInfo {
    name: u32,
    #[serde(rename = "levelParams")]
    uparams: Vec<u32>,
    #[serde(rename = "type")]
    ty: u32,
    all: Vec<u32>,
    ctors: Vec<u32>,
    #[serde(rename = "isRec")]
    is_rec: bool,
    #[serde(rename = "isReflexive")]
    is_reflexive: bool,
    #[serde(rename = "numIndices")]
    num_indices: u16,
    #[serde(rename = "numNested")]
    num_nested: u16,
    #[serde(rename = "numParams")]
    num_params: u16,
    #[serde(rename = "isUnsafe")]
    is_unsafe: bool
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Deserialize)]
struct Constructor {
    name: u32,
    #[serde(rename = "levelParams")]
    uparams: Vec<u32>,
    #[serde(rename = "type")]
    ty: u32,
    #[serde(rename = "isUnsafe")]
    is_unsafe: bool,
    cidx: u16,
    #[serde(rename = "numParams")]
    num_params: u16,
    #[serde(rename = "numFields")]
    num_fields: u16,
    induct: u32
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Deserialize)]
struct Recursor {
    name: u32,
    #[serde(rename = "levelParams")]
    uparams: Vec<u32>,
    #[serde(rename = "type")]
    ty: u32,
    #[serde(rename = "isUnsafe")]
    is_unsafe: bool,
    #[serde(rename = "numParams")]
    num_params: u16,
    #[serde(rename = "numIndices")]
    num_indices: u16,
    #[serde(rename = "numMotives")]
    num_motives: u16,
    #[serde(rename = "numMinors")]
    num_minors: u16,
    rules: Vec<RecursorRule>,
    all: Vec<u32>,
    k: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
enum ExportJsonVal<'a> {
    // The exporter metadata, incl. info about the lean, exporter, and format versions used
    // to create the export file.
    #[serde(rename = "meta")]
    Metadata(FileMeta<'a>),
    #[serde(rename = "str")]
    NameStr {
        pre: u32,
        str: Cow<'a, str>
    },
    #[serde(rename = "num")]
    NameNum {
        pre: u32,
        i: u32
    },
    #[serde(rename = "succ")]
    LevelSucc(u32),
    #[serde(rename = "max")]
    LevelMax([u32; 2]),
    #[serde(rename = "imax")]
    LevelIMax([u32; 2]),
    #[serde(rename = "param")]
    LevelParam(u32),
    #[serde(rename = "natVal", deserialize_with = "deserialize_biguint_from_string")]
    NatLit(BigUint),
    #[serde(rename = "strVal")]
    StrLit(Cow<'a, str>),
    #[serde(rename = "mdata")]
    ExprMData {
        expr: u32,
        data: serde_json::Value
    },
    #[serde(rename = "letE")]
    ExprLet {
        name: u32,
        #[serde(rename = "type")]
        ty: u32,
        value: u32,
        body: u32,
        nondep: bool
    },
    #[serde(rename = "const")]
    ExprConst {
        name: u32,
        #[serde(rename = "us")]
        levels: Vec<u32>
    },
    #[serde(rename = "app")]
    ExprApp {
        #[serde(rename = "fn")]
        fun: u32,
        arg: u32 
    },
    #[serde(rename = "forallE")]
    ExprPi {
        #[serde(rename = "name")]
        binder_name: u32,
        #[serde(rename = "type")]
        binder_type: u32,
        body: u32,
        #[serde(rename = "binderInfo")]
        binder_info: BinderStyle

    },
    #[serde(rename = "lam")]
    ExprLambda {
        #[serde(rename = "name")]
        binder_name: u32,
        #[serde(rename = "type")]
        binder_type: u32,
        body: u32,
        #[serde(rename = "binderInfo")]
        binder_info: BinderStyle
    },
    #[serde(rename = "proj")]
    ExprProj {
        #[serde(rename = "typeName")]
        type_name: u32,
        idx: u32,
        #[serde(rename = "struct")]
        structure: u32,
    },
    #[serde(rename = "sort")]
    ExprSort(u32),
    #[serde(rename = "bvar")]
    ExprBVar(u16),
    #[serde(rename = "axiom")]
    Axiom {
        name: u32,
        #[serde(rename = "levelParams")]
        uparams: Vec<u32>,
        #[serde(rename = "type")]
        ty: u32,
        #[serde(rename = "isUnsafe")]
        is_unsafe: bool
    },
    #[serde(rename = "thm")]
    Thm {
        name: u32,
        #[serde(rename = "levelParams")]
        uparams: Vec<u32>,
        #[serde(rename = "type")]
        ty: u32,
        value: u32,
    },
    #[serde(rename = "def")]
    Defn {
        name: u32,
        #[serde(rename = "levelParams")]
        uparams: Vec<u32>,
        #[serde(rename = "type")]
        ty: u32,
        value: u32,
        #[serde(rename = "hints")]
        hint: ReducibilityHint,
        //all: Vec<usize>,
        safety: DefinitionSafety
    },
    #[serde(rename = "opaque")]
    Opaque {
        name: u32,
        #[serde(rename = "levelParams")]
        uparams: Vec<u32>,
        #[serde(rename = "type")]
        ty: u32,
        value: u32,
        #[serde(rename = "isUnsafe")]
        is_unsafe: bool
    },
    #[serde(rename = "quot")]
    Quot {
        name: u32,
        #[serde(rename = "levelParams")]
        uparams: Vec<u32>,
        #[serde(rename = "type")]
        ty: u32,
        #[serde(rename = "kind")]
        kind: QuotKind
    },
    #[serde(rename = "inductive")]
    Inductive {
        #[serde(rename = "types")]
        ind_vals: Vec<IndInfo>,
        #[serde(rename = "ctors")]
        ctor_vals: Vec<Constructor>,
        #[serde(rename = "recs")]
        rec_vals: Vec<Recursor>
    },
}

pub mod binary;

pub fn parse_export_file<'p, R: BufRead>(
    buf_reader: R,
    config: Config,

) -> Result<(crate::util::ExportFile<'p>, Vec<String>), Box<dyn Error>> {
    let mut parser = Parser::new(buf_reader, config);
    let mut line_buffer = String::new();

    loop {
        let amt = parser.buf_reader.read_line(&mut line_buffer)?;
        if amt == 0 {
            break
        }
        parser.go1(line_buffer.as_str())?;
        parser.line_num += 1;
        line_buffer.clear();
    }
    parser.finish()
}

impl<'a, R: BufRead> Parser<'a, R> {
    /// Everything `parse_export_file` does after the last record; shared with the binary parser.
    fn finish(self) -> Result<(crate::util::ExportFile<'a>, Vec<String>), Box<dyn Error>> {
        let parser = self;
    // If the execution config has `unknown_pp_declar_hard_error: true`, and a `pp_declars` 
    // that includes `foo`, then we return early with an error if no `foo` declaration is present 
    // in the export file.
    if parser.config.unknown_pp_declar_hard_error {
        if let Some(pp_declars) = parser.config.pp_declars.as_ref() {
            let mut pp_declar_names = pp_declars.iter().map(|s| s.as_str()).collect::<crate::util::FxHashSet<&str>>();
            for declar_name in parser.declars.keys() {
                let n = parser.name_to_string(*declar_name);
                pp_declar_names.remove(n.as_str());
            }
            if pp_declar_names.len() > 0 {
                let list = pp_declar_names.into_iter().collect::<Vec<&str>>();
                return Err(Box::from(format!("these pp_declars were not found in the exported environment: {:#?}", list)))
            }
        }
    }
    
    let name_cache = parser.dag.mk_name_cache();
    let const_cache = parser.dag.mk_const_cache(&name_cache);
    // Maps inductive names to exported recursor names. This is later reused in the inductive
    // module to require that the set of derived recursors matches the set of exported recursors,
    // so that additional "unassociated" recursors cannot be added to the environment.
    let mut ind_name_to_recursor_names = new_fx_hash_map();
    for declar in parser.declars.values() {
        match declar {
            Declar::Constructor(ConstructorData {inductive_name, info, ..}) => {
                match parser.declars.get(inductive_name).unwrap() {
                    Declar::Inductive(InductiveData {all_ctor_names, ..}) => {
                        assert!(all_ctor_names.contains(&info.name))
                    },
                    _ => panic!("failed to find inductive {:?}", parser.name_to_string(*inductive_name))
                }
            }
            Declar::Recursor(RecursorData {all_inductives, info, ..}) => {
                for ind_name in all_inductives.iter().copied() {
                    ind_name_to_recursor_names.entry(ind_name).or_insert(new_fx_hash_set()).insert(info.name);
                }
            },
            _ => continue
        }
    }
    
    let export_file = crate::util::ExportFile {
        dag: parser.dag,
        declars: parser.declars,
        notations: parser.notations,
        name_cache,
        const_cache,
        config: parser.config,
        mutual_block_sizes: parser.mutual_block_sizes,
        ind_name_to_recursor_names,
    };
    Ok((export_file, parser.skipped))
    }
}

impl<'a, R: BufRead> Parser<'a, R> {
    pub fn new(buf_reader: R, config: Config) -> Self {
        Self::with_capacities(buf_reader, config, DagCapacities::default())
    }

    pub(crate) fn with_capacities(buf_reader: R, config: Config, caps: DagCapacities) -> Self {
        let mut level_has_param_flags = Vec::with_capacity(caps.levels.max(1));
        level_has_param_flags.push(false);
        Self {
            buf_reader,
            line_num: 0usize,
            dag: LeanDag::with_capacities(&config, caps),
            declars: DeclarTable::with_capacity(caps.declars, caps.names),
            notations: new_fx_hash_map(),
            config,
            skipped: Vec::new(),
            mutual_block_sizes: new_fx_hash_map(),
            levels_buf: Vec::with_capacity(8),
            level_has_param_flags,
        }
    }
    
    fn axiom_permitted(&self, n: NamePtr<'a>) -> bool {
        self.config.unsafe_permit_all_axioms ||
            self.config.permitted_axioms.as_ref().map(|v| v.contains(&self.name_to_string(n))).unwrap_or(false)
    }

    fn num_loose_bvars(&self, e: ExprPtr<'a>) -> u16 {
        self.dag.exprs.get_index(e.idx()).unwrap().num_loose_bvars()
    }

    fn has_fvars(&self, e: ExprPtr<'a>) -> bool { self.dag.exprs.get_index(e.idx()).unwrap().has_fvars() }

    fn has_univ_params(&self, e: ExprPtr<'a>) -> bool {
        self.dag.exprs.get_index(e.idx()).unwrap().has_univ_params()
    }

    #[inline]
    fn level_has_param(&self, l: LevelPtr<'a>) -> bool {
        self.level_has_param_flags[l.idx()]
    }

    fn get_name_ptr(&self, idx: u32) -> NamePtr<'a> {
        let out = crate::util::Ptr::from(DagMarker::ExportFile, idx as usize);
        assert!((idx as usize) < self.dag.names.len());
        out
    }

    fn get_level_ptr(&self, idx: u32) -> LevelPtr<'a> {
        let out = crate::util::Ptr::from(DagMarker::ExportFile, idx as usize);
        assert!((idx as usize) < self.dag.levels.len(), "level back-reference {} must refer to an earlier level", idx);
        out
    }
    fn get_names(&self, idxs: &[u32]) -> Vec<NamePtr<'a>> {
        let mut names = Vec::new();
        for idx in idxs.iter().copied() {
            assert!(self.dag.names.get_index(idx as usize).is_some());
            names.push(NamePtr::from(DagMarker::ExportFile, idx as usize));
        }
        names
    }

    fn intern_levels_buf(&mut self) -> LevelsPtr<'a> {
        let idx = if let Some(idx) = self.dag.uparams.get_index_of(self.levels_buf.as_slice()) {
            idx
        } else {
            self.dag.uparams.insert_full(Arc::from(self.levels_buf.as_slice())).0
        };
        LevelsPtr::from(DagMarker::ExportFile, idx)
    }

    fn get_uparams_ptr(&mut self, name_idxs: &[u32]) -> LevelsPtr<'a> {
        self.levels_buf.clear();
        for name_idx in name_idxs.iter().copied() {
            let name_ptr = self.get_name_ptr(name_idx);
            let hash = hash64!(crate::level::PARAM_HASH, name_ptr);
            // Has to already exist
            match self.dag.levels.get_index_of(&Level::Param(name_ptr, hash)) {
                Some(idx) => {
                    self.levels_buf.push(LevelPtr::from(DagMarker::ExportFile, idx as usize));
                }
                None => {
                    panic!("universe parameter {:?} must already exist as a in export file", self.name_to_string(name_ptr))
                }
            }
        }
        self.intern_levels_buf()
    }

    fn get_levels_ptr(&mut self, idxs: &[u32]) -> LevelsPtr<'a> {
        self.levels_buf.clear();
        for idx in idxs.iter().copied() {
            self.levels_buf.push(self.get_level_ptr(idx));
        }
        self.intern_levels_buf()
    }

    /// Check ownership before flattening a block into the declaration map. The
    /// reconstruction checks follow the exported `all` and `ctors` lists, so
    /// those lists must cover exactly the declarations actually in this block.
    fn check_inductive_block(
        &self,
        types: &[IndInfo],
        ctors: &[Constructor],
        recs: &[Recursor],
    ) -> Result<(), Box<dyn Error>> {
        fn same_names(names: &[u32], expected: &FxHashSet<u32>) -> bool {
            names.len() == expected.len() && names.iter().copied().collect::<FxHashSet<_>>() == *expected
        }

        let error = |message: String| -> Box<dyn Error> {
            format!("invalid inductive block at line {}: {}", self.line_num + 1, message).into()
        };
        if types.is_empty() {
            return Err(error("expected at least one inductive type".to_owned()))
        }

        let mut member_names = new_fx_hash_set();
        for name in types.iter().map(|t| t.name)
            .chain(ctors.iter().map(|c| c.name))
            .chain(recs.iter().map(|r| r.name))
        {
            if !member_names.insert(name) {
                return Err(error(format!("duplicate declaration name index {}", name)))
            }
        }

        let type_names = types.iter().map(|t| t.name).collect::<FxHashSet<_>>();
        let mut ctors_by_type = new_fx_hash_map();
        for ctor in ctors {
            if !type_names.contains(&ctor.induct) {
                return Err(error(format!("constructor {} must belong to an inductive in the same block", ctor.name)))
            }
            ctors_by_type.entry(ctor.induct).or_insert_with(new_fx_hash_set).insert(ctor.name);
        }

        let empty = new_fx_hash_set();
        for ty in types {
            if !same_names(&ty.all, &type_names) {
                return Err(error(format!("inductive {} must list exactly the block's types without duplicates", ty.name)))
            }
            let expected_ctors = ctors_by_type.get(&ty.name).unwrap_or(&empty);
            if !same_names(&ty.ctors, expected_ctors) {
                return Err(error(format!("inductive {} must list exactly its constructors in this block without duplicates", ty.name)))
            }
        }

        for rec in recs {
            if !same_names(&rec.all, &type_names) {
                return Err(error(format!("recursor {} must list exactly the block's types without duplicates", rec.name)))
            }
            // Rule constructors may belong to earlier container types for a
            // nested inductive. Reconstruction validates those associations.
        }
        Ok(())
    }

    fn get_expr_ptr(&self, idx: u32) -> ExprPtr<'a> {
        let out = crate::util::Ptr::from(DagMarker::ExportFile, idx as usize);
        assert!((idx as usize) < self.dag.exprs.len());
        out
    }

    // Used for the axiom whitelist feature.
    fn name_to_string(&self, mut n: NamePtr<'a>) -> String {
        let mut parts: Vec<String> = Vec::new();
        loop {
            match self.dag.names.get_index(n.idx()).copied().unwrap() {
                Name::Anon => break,
                Name::Str(pfx, sfx, _) => {
                    parts.push(self.dag.strings.get_index(sfx.idx()).unwrap().to_string());
                    n = pfx;
                }
                Name::Num(pfx, sfx, _) => {
                    parts.push(sfx.to_string());
                    n = pfx;
                }
            }
        }
        let mut out = String::new();
        for p in parts.into_iter().rev() {
            if !out.is_empty() && !p.is_empty() {
                out.push('.');
            } else if !out.is_empty() && p.is_empty() {
                out.push('.');
            }
            out.push_str(&p);
        }
        out
    }

    fn go1(&mut self, line: &str) -> Result<(), Box<dyn Error>> {
        let ExportJsonObject {val, i: assigned_idx} = serde_json::from_str::<ExportJsonObject>(line)?;
        self.apply(val, assigned_idx)
    }

    /// Insert one decoded record. The JSON and binary front ends both end here, so every
    /// validation (back-ref continuity, duplicates, bounds, policy) is the same code.
    fn apply(&mut self, val: ExportJsonVal<'_>, assigned_idx: Option<BackRef>) -> Result<(), Box<dyn Error>> {
        use ExportJsonVal::*;
        match val {
            Metadata(json_val) => {
                // The format of an export is the one its first record states.
                if self.line_num != 0 {
                    return Err(format!("a second metadata record, at record {}", self.line_num + 1).into());
                }
                let _ = check_semver(&json_val)?;
            }
            NameStr {pre, str} => {
                self.apply_name_str(pre, str.as_ref(), assigned_idx);
            }
            NameNum {pre, i} => {
                self.apply_name_num(pre, i, assigned_idx);
            }
            NatLit(big_uint) => {
                self.apply_nat_lit(big_uint, assigned_idx)?;
            }
            StrLit(cow_str) => {
                self.apply_str_lit(cow_str.as_ref(), assigned_idx)?;
            }
            LevelSucc(l) => {
                self.apply_level_succ(l, assigned_idx);
            }
            LevelMax([l, r]) => {
                self.apply_level_max(l, r, assigned_idx);
            }
            LevelIMax([l, r]) => {
                self.apply_level_imax(l, r, assigned_idx);
            }
            LevelParam(var_idx) => {
                self.apply_level_param(var_idx, assigned_idx);
            }
            ExprSort(level) => {
                self.apply_expr_sort(level, assigned_idx);
            }
            ExprMData {..} => {
                eprintln!("Expr.mdata not supported");
                std::process::exit(2);
            }
            ExprConst {name, levels} => {
                self.apply_expr_const(name, &levels, assigned_idx);
            }
            ExprApp {fun, arg} => {
                self.apply_expr_app(fun, arg, assigned_idx);
            }
            ExprBVar(dbj_idx) => {
                self.apply_expr_bvar(dbj_idx, assigned_idx);
            }
            ExprLambda {binder_name, binder_type, binder_info, body} => {
                self.apply_expr_lambda(binder_name, binder_type, binder_info, body, assigned_idx);
            }
            ExprPi {binder_name, binder_type, binder_info, body} => {
                self.apply_expr_pi(binder_name, binder_type, binder_info, body, assigned_idx);
            }
            ExprLet {name, ty, value, body, nondep} => {
                self.apply_expr_let(name, ty, value, body, nondep, assigned_idx);
            }
            ExprProj {type_name, idx, structure: struct_} => {
                self.apply_expr_proj(type_name, idx, struct_, assigned_idx);
            }
            Axiom {name, ty, uparams, is_unsafe} => {
                self.apply_axiom(name, ty, &uparams, is_unsafe)?;
            }
            Defn {name, ty, uparams, value, hint, safety} => {
                self.apply_defn(name, ty, &uparams, value, hint, safety);
            }
            Thm {name, ty, uparams, value} => {
                self.apply_thm(name, ty, &uparams, value);
            }
            Opaque {name, ty, uparams, value, is_unsafe} => {
                self.apply_opaque(name, ty, &uparams, value, is_unsafe);
            }
            Quot {name, ty, uparams, ..} => {
                self.apply_quot(name, ty, &uparams);
            }
            Inductive {ind_vals, ctor_vals, rec_vals} => {
                self.check_inductive_block(&ind_vals, &ctor_vals, &rec_vals)?;
                let block_start = self.declars.len();
                let block_size = ind_vals.len() + ctor_vals.len() + rec_vals.len();
                for IndInfo {name, ty, uparams, all, ctors, is_rec, num_nested, num_params, num_indices, is_unsafe, ..} in ind_vals {
                    assert!(!is_unsafe);
                    let name = self.get_name_ptr(name);
                    self.mutual_block_sizes.insert(name, (block_start, block_size));
                    let uparams = self.get_uparams_ptr(&uparams);
                    let ty = self.get_expr_ptr(ty);
                    let all_ind_names =  Arc::from(self.get_names(&all)); 
                    let all_ctor_names = Arc::from(self.get_names(&ctors)); 
                    let inductive = Declar::Inductive(InductiveData {
                        info: DeclarInfo { name, uparams, ty },
                        is_recursive: is_rec,
                        is_nested: num_nested > 0,
                        num_params,
                        num_indices,
                        all_ind_names,
                        all_ctor_names,
                    });
                    assert!(self.declars.insert(name, inductive).is_none());
                }
                for Constructor {name, uparams, ty, is_unsafe, induct, cidx, num_params, num_fields, ..}  in ctor_vals {
                    assert!(!is_unsafe);
                    let name = self.get_name_ptr(name);
                    let ty = self.get_expr_ptr(ty);
                    let uparams = self.get_uparams_ptr(&uparams);
                    let info = DeclarInfo { name, ty, uparams };
                    let parent_inductive = self.get_name_ptr(induct);
                    let ctor_idx = cidx;
                    let ctor = Declar::Constructor(ConstructorData {
                        info,
                        inductive_name: parent_inductive,
                        ctor_idx,
                        num_params,
                        num_fields,
                    });
                    assert!(self.declars.insert(name, ctor).is_none());
                }
                for Recursor {name, uparams, ty, rules, is_unsafe, num_params, num_indices, num_motives, num_minors, k, all, ..} in rec_vals {
                    assert!(!is_unsafe);
                    let name = self.get_name_ptr(name);
                    let ty = self.get_expr_ptr(ty);
                    let uparams = self.get_uparams_ptr(&uparams);
                    let info = DeclarInfo { name, ty, uparams };
                    let rules = rules.into_iter().map(|RecursorRule {rhs, ctor, nfields}| 
                        crate::env::RecRule {
                            val: self.get_expr_ptr(rhs),
                            ctor_name: self.get_name_ptr(ctor),
                            ctor_telescope_size_wo_params: nfields
                        }
                    ).collect::<Vec<_>>();
                    let all_inductives = self.get_names(&all);
                    let recursor = Declar::Recursor(RecursorData {
                        info,
                        all_inductives: Arc::from(all_inductives),
                        num_params,
                        num_indices,
                        num_motives,
                        num_minors,
                        rec_rules: Arc::from(rules),
                        is_k: k,
                    });
                    assert!(self.declars.insert(name, recursor).is_none())
                }
            }
        }
        Ok(())
    }

    fn apply_name_str(&mut self, pre: u32, s: &str, assigned_idx: Option<BackRef>) {
        let pfx = self.get_name_ptr(pre);
        let sfx = StringPtr::from(DagMarker::ExportFile, self.dag.strings.insert_str(s).0);
        let hash = hash64!(crate::name::STR_HASH, pfx, sfx);
        let insert_result = self.dag.names.insert_full(Name::Str(pfx, sfx, hash));
        assigned_idx.unwrap().assert_in(insert_result);
    }

    fn apply_name_num(&mut self, pre: u32, i: u32, assigned_idx: Option<BackRef>) {
        let pfx = self.get_name_ptr(pre);
        let sfx = i as u64;
        let hash = hash64!(crate::name::NUM_HASH, pfx, sfx);
        let insert_result = self.dag.names.insert_full(Name::Num(pfx, sfx, hash));
        assigned_idx.unwrap().assert_in(insert_result);
    }

    fn apply_nat_lit(&mut self, big_uint: BigUint, assigned_idx: Option<BackRef>) -> Result<(), Box<dyn Error>> {
        if !self.config.nat_extension {
            return Err(Box::<dyn Error>::from(format!(
                "Nat lit extension disallowed by checker execution config, but export file contains a nat literal at record {}",
                self.line_num + 1
            )));
        }
        let num_ptr = BigUintPtr::from(DagMarker::ExportFile, self.dag.bignums.as_mut().unwrap().insert_full(big_uint).0);
        let insert_result = self.dag.exprs.insert_full(Expr::NatLit { ptr: num_ptr });
        assigned_idx.unwrap().assert_ie(insert_result);
        Ok(())
    }

    fn apply_str_lit(&mut self, s: &str, assigned_idx: Option<BackRef>) -> Result<(), Box<dyn Error>> {
        if !self.config.string_extension {
            return Err(Box::<dyn Error>::from(format!(
                "String lit extension disallowed by checker execution config, but export file contains a string literal at record {}",
                self.line_num + 1
            )));
        }
        let string_ptr = StringPtr::from(DagMarker::ExportFile, self.dag.strings.insert_str(s).0);
        let insert_result = self.dag.exprs.insert_full(Expr::StringLit { ptr: string_ptr });
        assigned_idx.unwrap().assert_ie(insert_result);
        Ok(())
    }

    fn apply_level_succ(&mut self, l: u32, assigned_idx: Option<BackRef>) {
        let l = self.get_level_ptr(l);
        let has_param = self.level_has_param_flags[l.idx()];
        let hash = hash64!(crate::level::SUCC_HASH, l);
        let insert_result = self.dag.levels.insert_full(Level::Succ(l, hash));
        assigned_idx.unwrap().assert_il(insert_result);
        self.level_has_param_flags.push(has_param);
    }

    fn apply_level_max(&mut self, l: u32, r: u32, assigned_idx: Option<BackRef>) {
        let l = self.get_level_ptr(l);
        let r = self.get_level_ptr(r);
        let has_param = self.level_has_param_flags[l.idx()] || self.level_has_param_flags[r.idx()];
        let hash = hash64!(crate::level::MAX_HASH, l, r);
        let insert_result = self.dag.levels.insert_full(Level::Max(l, r, hash));
        assigned_idx.unwrap().assert_il(insert_result);
        self.level_has_param_flags.push(has_param);
    }

    fn apply_level_imax(&mut self, l: u32, r: u32, assigned_idx: Option<BackRef>) {
        let l = self.get_level_ptr(l);
        let r = self.get_level_ptr(r);
        let has_param = self.level_has_param_flags[l.idx()] || self.level_has_param_flags[r.idx()];
        let hash = hash64!(crate::level::IMAX_HASH, l, r);
        let insert_result = self.dag.levels.insert_full(Level::IMax(l, r, hash));
        assigned_idx.unwrap().assert_il(insert_result);
        self.level_has_param_flags.push(has_param);
    }

    fn apply_level_param(&mut self, var_idx: u32, assigned_idx: Option<BackRef>) {
        let n = self.get_name_ptr(var_idx);
        let hash = hash64!(crate::level::PARAM_HASH, n);
        let insert_result = self.dag.levels.insert_full(Level::Param(n, hash));
        assigned_idx.unwrap().assert_il(insert_result);
        self.level_has_param_flags.push(true);
    }

    fn apply_expr_sort(&mut self, level: u32, assigned_idx: Option<BackRef>) {
        let level = self.get_level_ptr(level);
        let has_univ_params = self.level_has_param(level);
        let insert_result = self.dag.exprs.insert_full(Expr::Sort { level, has_univ_params });
        assigned_idx.unwrap().assert_ie(insert_result);
    }

    fn apply_expr_const(&mut self, name: u32, levels: &[u32], assigned_idx: Option<BackRef>) {
        let name = self.get_name_ptr(name);
        let levels = self.get_levels_ptr(levels);
        let has_univ_params = self
            .dag
            .uparams
            .get_index(levels.idx())
            .unwrap()
            .iter()
            .copied()
            .any(|l| self.level_has_param(l));
        let insert_result = self.dag.exprs.insert_full(Expr::Const { name, levels, has_univ_params });
        assigned_idx.unwrap().assert_ie(insert_result);
    }

    fn apply_expr_app(&mut self, fun: u32, arg: u32, assigned_idx: Option<BackRef>) {
        let fun = self.get_expr_ptr(fun);
        let arg = self.get_expr_ptr(arg);
        let num_bvars = self.num_loose_bvars(fun).max(self.num_loose_bvars(arg));
        let locals = self.has_fvars(fun) || self.has_fvars(arg);
        let univs = self.has_univ_params(fun) || self.has_univ_params(arg);
        let insert_result = self.dag.exprs.insert_full(Expr::App {
            fun,
            arg,
            num_loose_bvars: num_bvars,
            has_fvars: locals,
            has_univ_params: univs,
        });
        assigned_idx.unwrap().assert_ie(insert_result);
    }

    fn apply_expr_bvar(&mut self, dbj_idx: u16, assigned_idx: Option<BackRef>) {
        let insert_result = self.dag.exprs.insert_full(Expr::Var { dbj_idx });
        assigned_idx.unwrap().assert_ie(insert_result);
    }

    fn apply_expr_lambda(
        &mut self,
        binder_name: u32,
        binder_type: u32,
        binder_info: BinderStyle,
        body: u32,
        assigned_idx: Option<BackRef>,
    ) {
        let binder_name = self.get_name_ptr(binder_name);
        let binder_type = self.get_expr_ptr(binder_type);
        let body = self.get_expr_ptr(body);
        let num_bvars = self.num_loose_bvars(binder_type).max(self.num_loose_bvars(body).saturating_sub(1));
        let locals = self.has_fvars(binder_type) || self.has_fvars(body);
        let univs = self.has_univ_params(binder_type) || self.has_univ_params(body);
        let insert_result = self.dag.exprs.insert_full(Expr::Lambda {
            binder_name,
            binder_style: binder_info,
            binder_type,
            body,
            num_loose_bvars: num_bvars,
            has_fvars: locals,
            has_univ_params: univs,
        });
        assigned_idx.unwrap().assert_ie(insert_result);
    }

    fn apply_expr_pi(
        &mut self,
        binder_name: u32,
        binder_type: u32,
        binder_info: BinderStyle,
        body: u32,
        assigned_idx: Option<BackRef>,
    ) {
        let binder_name = self.get_name_ptr(binder_name);
        let binder_type = self.get_expr_ptr(binder_type);
        let body = self.get_expr_ptr(body);
        let num_bvars = self.num_loose_bvars(binder_type).max(self.num_loose_bvars(body).saturating_sub(1));
        let locals = self.has_fvars(binder_type) || self.has_fvars(body);
        let univs = self.has_univ_params(binder_type) || self.has_univ_params(body);
        let insert_result = self.dag.exprs.insert_full(Expr::Pi {
            binder_name,
            binder_style: binder_info,
            binder_type,
            body,
            num_loose_bvars: num_bvars,
            has_fvars: locals,
            has_univ_params: univs,
        });
        assigned_idx.unwrap().assert_ie(insert_result);
    }

    fn apply_expr_let(
        &mut self,
        name: u32,
        ty: u32,
        value: u32,
        body: u32,
        nondep: bool,
        assigned_idx: Option<BackRef>,
    ) {
        let binder_name = self.get_name_ptr(name);
        let binder_type = self.get_expr_ptr(ty);
        let val = self.get_expr_ptr(value);
        let body = self.get_expr_ptr(body);
        let num_bvars = self
            .num_loose_bvars(binder_type)
            .max(self.num_loose_bvars(val).max(self.num_loose_bvars(body).saturating_sub(1)));
        let locals = self.has_fvars(binder_type) || self.has_fvars(val) || self.has_fvars(body);
        let univs = self.has_univ_params(binder_type) || self.has_univ_params(val) || self.has_univ_params(body);
        let insert_result = self.dag.exprs.insert_full(Expr::Let {
            binder_name,
            binder_type,
            val,
            body,
            num_loose_bvars: num_bvars,
            flags: SubExprFlags::new(locals, univs, nondep),
        });
        assigned_idx.unwrap().assert_ie(insert_result);
    }

    fn apply_expr_proj(&mut self, type_name: u32, idx: u32, struct_: u32, assigned_idx: Option<BackRef>) {
        let ty_name = self.get_name_ptr(type_name);
        let structure = self.get_expr_ptr(struct_);
        let num_bvars = self.num_loose_bvars(structure);
        let locals = self.has_fvars(structure);
        let univs = self.has_univ_params(structure);
        let insert_result = self.dag.exprs.insert_full(Expr::Proj {
            ty_name,
            idx,
            structure,
            num_loose_bvars: num_bvars,
            has_fvars: locals,
            has_univ_params: univs,
        });
        assigned_idx.unwrap().assert_ie(insert_result);
    }

    fn apply_axiom(
        &mut self,
        name: u32,
        ty: u32,
        uparams: &[u32],
        is_unsafe: bool,
    ) -> Result<(), Box<dyn Error>> {
        if is_unsafe {
            eprintln!("unsafe axioms not supported");
            std::process::exit(2);
        }
        assert!(!is_unsafe);
        let name = self.get_name_ptr(name);
        let uparams = self.get_uparams_ptr(uparams);
        let ty = self.get_expr_ptr(ty);
        let info = DeclarInfo { name, ty, uparams };
        let axiom = Declar::Axiom { info };
        if self.axiom_permitted(name) {
            assert!(self.declars.insert(name, axiom).is_none());
        } else {
            let name_string = self.name_to_string(name);
            if self.config.unpermitted_axiom_hard_error {
                return Err(Box::from(format!("export file declares unpermitted axiom {:?}", name_string)));
            } else {
                self.skipped.push(name_string)
            }
        }
        Ok(())
    }

    fn apply_defn(
        &mut self,
        name: u32,
        ty: u32,
        uparams: &[u32],
        value: u32,
        hint: ReducibilityHint,
        safety: DefinitionSafety,
    ) {
        if matches!(safety, DefinitionSafety::Unsafe | DefinitionSafety::Partial) {
            eprintln!("unsafe and partial definitions not supported; found {:?}", safety);
            std::process::exit(2);
        }
        assert!(!matches!(safety, DefinitionSafety::Unsafe | DefinitionSafety::Partial));
        let name = self.get_name_ptr(name);
        let ty = self.get_expr_ptr(ty);
        let val = self.get_expr_ptr(value);
        let uparams = self.get_uparams_ptr(uparams);
        let info = DeclarInfo { name, ty, uparams };
        let definition = Declar::Definition { info, val, hint };
        assert!(self.declars.insert(name, definition).is_none());
    }

    fn apply_thm(&mut self, name: u32, ty: u32, uparams: &[u32], value: u32) {
        let name = self.get_name_ptr(name);
        let ty = self.get_expr_ptr(ty);
        let val = self.get_expr_ptr(value);
        let uparams = self.get_uparams_ptr(uparams);
        let info = DeclarInfo { name, ty, uparams };
        let theorem = Declar::Theorem { info, val };
        assert!(self.declars.insert(name, theorem).is_none());
    }

    fn apply_opaque(&mut self, name: u32, ty: u32, uparams: &[u32], value: u32, is_unsafe: bool) {
        if is_unsafe {
            eprintln!("unsafe opaques not supported");
            std::process::exit(2);
        }
        assert!(!is_unsafe);
        let name = self.get_name_ptr(name);
        let ty = self.get_expr_ptr(ty);
        let val = self.get_expr_ptr(value);
        let uparams = self.get_uparams_ptr(uparams);
        let info = DeclarInfo { name, ty, uparams };
        let definition = Declar::Opaque { info, val };
        assert!(self.declars.insert(name, definition).is_none());
    }

    fn apply_quot(&mut self, name: u32, ty: u32, uparams: &[u32]) {
        let name = self.get_name_ptr(name);
        let ty = self.get_expr_ptr(ty);
        let uparams = self.get_uparams_ptr(uparams);
        let info = DeclarInfo { name, ty, uparams };
        let quot = Declar::Quot { info };
        assert!(self.declars.insert(name, quot).is_none());
    }
}

/// Decimal string -> BigUint in sub-quadratic time. `BigUint::from_str` is quadratic in the digit count,
/// which makes nat literals with millions of digits (as in large `decide`/`norm_num` proofs) take days.
/// This splits the digit string by 10^(BASE_DIGITS * 2^j) and combines with big multiplications
/// (Karatsuba/Toom-3), so cost is that of multiplication times a log factor. Same value as `from_str`.
pub(crate) fn parse_decimal_fast(s: &str) -> Result<BigUint, String> {
    use std::str::FromStr;
    const BASE_DIGITS: usize = 2048;
    if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) {
        return Err("expected a non-empty string of ASCII digits".to_string());
    }
    let s = s.trim_start_matches('0');
    if s.is_empty() {
        return Ok(BigUint::ZERO);
    }
    fn go(s: &str, pows: &mut Vec<BigUint>) -> BigUint {
        if s.len() <= 2 * BASE_DIGITS {
            return BigUint::from_str(s).expect("validated nonempty ASCII digits");
        }
        // largest j with BASE_DIGITS * 2^j < s.len()
        let mut j = 0usize;
        while BASE_DIGITS << (j + 1) < s.len() { j += 1; }
        while pows.len() <= j {
            let next = match pows.last() {
                None => num_traits::pow::pow(BigUint::from(10u8), BASE_DIGITS),
                Some(last) => last * last,
            };
            pows.push(next);
        }
        let m = BASE_DIGITS << j;
        let (hi, lo) = s.split_at(s.len() - m);
        let hi_v = go(hi, pows);
        let lo_v = go(lo, pows);
        hi_v * &pows[j] + lo_v
    }
    let mut pows: Vec<BigUint> = Vec::new();
    Ok(go(s, &mut pows))
}

#[cfg(test)]
mod parse_decimal_fast_tests {
    use super::*;
    use std::str::FromStr;
    #[test]
    fn matches_from_str() {
        let mut x: u64 = 88172645463325252;
        let mut next = || { x ^= x << 13; x ^= x >> 7; x ^= x << 17; x };
        let lens = [1usize, 2, 9, 4095, 4096, 4097, 4098, 6144, 8191, 8192, 8193, 12345, 40000, 100_000, 300_001];
        for &l in &lens {
            for trial in 0..3 {
                let mut st = String::with_capacity(l);
                for i in 0..l {
                    let d = if trial == 1 && i < l / 2 { 0 } else { (next() % 10) as u8 }; // leading zeros too
                    st.push((b'0' + d) as char);
                }
                assert_eq!(parse_decimal_fast(&st).unwrap(), BigUint::from_str(&st).unwrap(), "len {l} trial {trial}");
            }
        }
        assert_eq!(parse_decimal_fast("0").unwrap(), BigUint::from(0u8));
        let nines = "9".repeat(20000);
        assert_eq!(parse_decimal_fast(&nines).unwrap(), BigUint::from_str(&nines).unwrap());
        assert!(parse_decimal_fast("").is_err());
        assert!(parse_decimal_fast("12a").is_err());
    }
}

/// Encode an NDJSON natural number in the byte order the binary export uses.
#[cfg(feature = "lookups")]
pub fn parse_nat_literal_bytes(s: &str) -> Result<Vec<u8>, String> {
    Ok(parse_decimal_fast(s)?.to_bytes_le())
}

/// Needed because the lean4export format serializes nat literals as strings: 
/// https://github.com/leanprover/lean4export/blob/ddeb0869b0b5679b0104e16291ffd929fbaa6a48/format_ndjson.md?plain=1#L186
fn deserialize_biguint_from_string<'de, D>(deserializer: D) -> Result<BigUint, D::Error>
where D: Deserializer<'de> {
    struct BigUintStringVisitor;

    impl<'de> Visitor<'de> for BigUintStringVisitor {
        type Value = BigUint;

        fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.write_str("a string containing a natural number")
        }

        fn visit_str<E>(self, v: &str) -> Result<BigUint, E> where E: DeError {
            parse_decimal_fast(v).map_err(|e| E::custom(format!("invalid BigUint decimal string: {e}")))
        }

        fn visit_string<E>(self, v: String) -> Result<BigUint, E> where E: DeError {
            self.visit_str(&v)
        }
    }
    deserializer.deserialize_str(BigUintStringVisitor)
}

mod semver_tests {
    use super::*;
    #[allow(dead_code)]
    fn mk_meta(s: &'static str) -> FileMeta<'static> {
        FileMeta {
            lean: LeanMeta { version: Cow::Borrowed(""), githash: Cow::Borrowed("") },
            exporter: ExporterMeta { version: Cow::Borrowed(""), name: Cow::Borrowed("") },
            format :FormatMeta { version: Cow::Borrowed(s) }
        }
    }

    #[test]
    fn test_ng() {
        let too_small = [
            "2.9.9",
            "2.9.99",
        ];
        let too_big = [
            "4.0.0",
            "4.1.0",
            "3.2.0",
            "3.2.1",
        ];

        for v in too_small {
            assert!(check_semver(&mk_meta(v)).is_err())
        }
        for v in too_big {
            assert!(check_semver(&mk_meta(v)).is_err())
        }
    }

    #[test]
    fn test_ok() {
        let ok = [
            "3.1.0",
            "3.1.9",
        ];
        for v in ok {
            assert!(check_semver(&mk_meta(v)).is_ok())
        }
    }
}
