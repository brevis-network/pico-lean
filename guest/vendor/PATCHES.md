# Vendored crates

## nanoda_lib

Upstream https://github.com/ammkrn/nanoda_lib at `7aa17cf6d5aca6a298db935f5a317076db2d1e25` (0.4.33),
copied without `.git`, `.github/`, `.gitignore`, `Cargo.lock`, `target/` and `test_resources/`
(the one directory under `test_resources/` is a fixture of this repository, see the eighth
change).

The copy differs from upstream in ten ways. `NANODA_PATCH` in the statement crate, which enters
the checker ids, names six of them, in this order: `pub-inductive-fields-v1` (the first below),
`binary-export-v2` (the second), `block-types-are-not-containers-v1` (the third),
`iterative-compact-dag-v1` (the fourth), `let-fvar-infer-v1` (the eighth) and `proj-cheap-whnf-v1`
(the tenth). The fifth is not in a guest, and the sixth, seventh and ninth change no result; none
of the four has a name there.

One change, in `src/env.rs`: the fields of `InductiveData` are `pub` instead of `pub(crate)`
(`info`, `is_recursive`, `is_nested`, `num_params`, `num_indices`, `all_ind_names`,
`all_ctor_names`). The statement crate hashes them into a public inductive block's digest, so a
trusted block binds every field the checker reads. No behaviour changes.

The guest never calls `check_all_declars` (it spawns a thread even with `num_threads = 1`); it
calls `ExportFile::check_declar` per declaration on the calling thread.

- `src/env.rs` uses `std::collections::HashSet` (RandomState) in a few places. Not patched: iteration order there does not reach any output, and the guest ran the T1/T2 test fixtures correctly on the pico target.

A second change adds a binary front end to the parser, so the guest does not parse JSON:

- `src/parser.rs`: `go1` is split into JSON decoding and `Parser::apply`, which inserts one decoded
  record; the post-processing at the end of `parse_export_file` moves into `Parser::finish`. Three
  error messages name the record number instead of printing the JSON line.
- `src/parser/binary.rs` (new): `ndjson_to_binary` (host-side encoder, untrusted) and
  `parse_export_binary`, which decodes each record into the same `ExportJsonVal` and hands it to
  the same `apply` and `finish`, so every check of the JSON path runs. It also refuses unsafe or
  partial records before `apply` (which would exit the process) and returns the format version
  of the leading metadata record. `apply` refuses a metadata record anywhere but first, for both
  front ends. `same_export` compares two parsed exports field by field for
  tests.

A third change is in the check itself, `src/inductive.rs`: `is_nested_ind_app` does not take a
type of the block being declared for a container. Lean's kernel looks a container up in the
environment from before the block (`is_nested_inductive_app` in its `inductive.cpp`), where the
block's types do not exist yet. Upstream nanoda finds them, because its environment already
holds the block, and takes `Foo (Foo Prop)` for `Foo` nested in itself: it accepts some such
blocks and does not return on others (nanoda_lib#101). With the change its positivity check
meets a block type that is not applied to the block's parameters, and refuses. The change can
only make nanoda refuse more. The guest's staging rule refuses these blocks before nanoda sees
them; this removes the cause as well.

A fourth change, the largest, rewrites how the checker walks its terms and how it stores them
(`iterative-compact-dag-v1`). Against upstream, `src/tc.rs` has 2,318 lines added and 1,017
removed, `src/expr.rs` 948 and 331, `src/level.rs` 330 and 136.

- *One loop in place of the type checker's recursion.* The entry points of `src/tc.rs`
  (`infer`, `whnf`, `whnf_no_unfolding`, `def_eq`, `try_reduce_nat`, `infer_then_whnf`,
  `infer_sort_of`) each start the same loop, `TypeChecker::eval`, over a `Vec` of `TcFrame`
  values on the heap (`eval_stack`). Where upstream's function calls another and waits, the
  loop pushes a frame for the call and a continuation frame, and the continuation takes the
  result as a `TcRet`. What the recursive functions kept in their locals is written out as
  state types (`InferAppState`, `InferPiState`, `InferLambdaState`, `InferProjState`,
  `DefEqBinderState`, `DefEqBodyState`, `LazyDeltaState`, `WhnfRecState`). On these paths the
  depth of a term no longer decides the depth of the native stack.
- *Explicit stacks elsewhere.* These walk a `Vec` in place of the native stack: in
  `src/expr.rs`, instantiation, abstraction, universe substitution and the searches (`inst_aux`,
  `abstr_aux`, `abstr_aux_levels`, `subst_aux`, `find_e`, `find_const`, `collect_uparams`); in
  `src/level.rs`, `simplify`, `subst_level`, `level_has_param`, `all_uparams_defined`,
  `is_never_zero` and `collect_params_aux`; in `src/inductive.rs`, `replace_all_nested` and
  `restore_replace`. `concat_name` in `src/name.rs` is a loop.
- *Smaller expressions.* An `Expr` no longer stores its 64-bit hash; it is 20 bytes, which a
  compile-time assertion in `src/expr.rs` holds. A projection's index is a `u32`, the flags of a
  `let` are one byte (`SubExprFlags`), and a node records whether it mentions a universe
  parameter (`has_univ_params`).
- *Tables.* The hash-consing sets are `InternSet` (`src/util.rs`), a `Vec` of the values with a
  `hashbrown::HashTable<u32>` of their indices, in place of `indexmap::IndexSet`; the crate
  gains the dependencies `hashbrown` and `equivalent`. The parser can create the tables of a
  `LeanDag` at given capacities (`DagCapacities`). `UniqueHasher` multiplies the index it is
  given by an odd constant.

The rules of the check are meant to be upstream's: the change is in how terms are walked and
stored. Nothing in this file shows that the rewritten checker accepts exactly what upstream
accepts; that rests on the tests, and it is the checker the ids name.

A fifth change is for host builds only and is not in the guest: `src/lookup.rs` (new, behind
the feature `lookups`, which the statement crate's `host` feature turns on) records which
declarations a check looks up, and `Env::get_old_declar` in `src/env.rs` tells it, in a statement
that the guest's build compiles out. It is added at the end of an existing line, and the module's
declaration at the end of `src/lib.rs`, so no line of the guest's code moves. The host uses it to
give a leaf of a split proof only the declarations its checks look up.

A sixth change is to cost only. `src/expr.rs` empties five per-call tables of `ExprCache`
(`inst_cache`, `subst_cache`, `abstr_cache`, `abstr_cache_levels`, `alpha_eq_visited`) with
`reset_scratch_map` and `reset_scratch_set` of `src/util.rs`. These replace a table by a new,
empty one when its capacity is above 1,024 and it is less than one eighth full, and clear it
otherwise. `clear` rewrites one control byte for every bucket, whatever the table holds, and in
the guest each 64 KiB of that is 8,192 rows of the memory-copy chip: after one large term had
grown a table, every small call paid for its full size. No result changes: each of these tables
is a cache of one call and is empty at the start of the next either way.

A seventh change is to cost only. `src/util.rs` adds `reset_scratch_vec` and `src/expr.rs` keeps
the explicit traversal stacks of `alpha_eq`, `inst`, `abstr` and `subst_aux` on `ExprCache` so
calls reuse them instead of allocating new vectors. `src/util.rs` and `src/level.rs` add
`read_levels_slice` to borrow universe-level lists without atomic `Arc` reference-count updates
and fast-path shallow universe simplification and substitution without heap maps or vectors.
`src/tc.rs` stores short argument spines and universe lists inline (`AppArgs`, `InlineLevels`),
unboxes `WhnfRecState` inside `TcFrame`, and recycles per-declaration trampoline state boxes on
`TypeChecker`. No result changes.

An eighth change is in the typing of `let`: `src/tc.rs`, `src/expr.rs` and `src/util.rs`, with
arms for the new variant in `src/inductive.rs`, `src/debug_printer.rs` and `src/pretty_printer.rs`.
Lean's kernel (`infer_let` in its `type_checker.cpp`) opens a `let` with a free variable whose
type is the declared type, infers the body under it, runs `cheap_beta_reduce` on the result, and
keeps the `let` in the inferred type only when that type mentions the variable. Upstream nanoda
substitutes the value into the body first: every use of the variable then carries a copy of the
value, and the body's types take the value's shape instead of the declared type, which for a
proof bound by `let` and used under `Eq.rec` made nanoda allocate gigabytes where Lean needs
megabytes. The change adds the let-local, `Expr::LetLocal`, whose identity holds the value as
well as the level (levels are reused within a declaration, and the checker's caches are keyed by
expression), which `whnf_core` unfolds to its value (zeta) and `infer` types by its declared
type; both `infer` flags go through it, and `infer_lambda` gets Lean's `cheap_beta_reduce` too.
What the checker accepts in principle does not change, the inferred type being definitionally
equal to the one before; but it is another expression and the work differs, so what the guest
accepts within its budget does, and `NANODA_PATCH` carries `let-fvar-infer-v1`. The declaration
that motivated it, `approxDoubleExt` of an elliptic-logarithms development, took 2,486 MB of
guest heap in the native precheck before and 3.5 MB after; some let-heavy declarations allocate
more (up to 5.5×), 0.5–0.7% of a large export's total. `test_resources/InferLet` (new) holds a
fixture for the shapes, with `src/tests/infer_let.rs` (listed in `src/tests.rs`).

A ninth change is to cost only. `src/util.rs` skips probing `export_file.dag` in
`TcCtx::alloc_*` whenever a node contains free variables or references a `TcCtx`-allocated child
pointer (which cannot exist in the parsed export), introduces `StringInternSet` (a single
contiguous UTF-8 arena in place of per-string `Cow<str>` allocations), adds `CheckerWorkspace`
to reuse the temporary `LeanDag`, `ExprCache`, `TcCache`, evaluation stack, and frame box pools
across declarations (checking each declaration by `EnvLimit::ByIndex` via `check_declar_at`),
and packs `SortedPair`, `inst_cache`/`abstr_cache` keys, and split `defeq_fail_cache` /
`defeq_fail_eager_cache` entries into 64-bit integers hashed with `UniqueHasher`. `src/env.rs`
replaces `ExportFile::declars`'s `FxIndexMap` with `DeclarTable` (flat `Vec` + `NamePtr` array
index for `O(1)` `Env::get_old_declar` lookups) and removes temporary `HashSet` allocations from
`aux_data_ck`. `src/parser.rs` and `src/parser/binary.rs` cache `level_has_param` per level
index in `O(1)`, pre-count `string_bytes` in `prescan_counts`, and decode binary `u32` lists
into a reusable scratch buffer. `src/lookup.rs` (host-only `lookups` feature) also counts
`TypeChecker::eval` steps. No result changes.

A tenth change is in `src/tc.rs` (`proj-cheap-whnf-v1`), where definitional equality meets two
projections of the same field, `a.i =?= b.i`. Because `whnf_core` leaves a projection whose
structure is not a constructor application un-reduced, comparing a beta/zeta redex such as
`(fun i => c i) t` against `c t` inside matching projections previously entered lazy delta
reduction directly and unfolded the definition chain under `c` instead of noticing that both
structures reduce to the same term. `try_def_eq_proj_or_whnf` now compares the `whnf_core`
(`cheap_proj = true`) forms of both structures first: if `def_eq_quick_check_sync` returns
`Some(true)` the projections are equal immediately; otherwise checking continues unchanged via
`CallLazyDeltaStep` on the original structures. Although it changes no mathematical verdict, a
check that previously exhausted guest heap on the unfolding path can now succeed within budget, so
`NANODA_PATCH` carries `proj-cheap-whnf-v1`.
