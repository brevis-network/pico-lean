# Vendored crates

## nanoda_lib

Upstream https://github.com/ammkrn/nanoda_lib at `7aa17cf6d5aca6a298db935f5a317076db2d1e25` (0.4.33),
copied without `.git`, `target/` and `test_resources/`.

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

A fourth change is for host builds only and is not in the guest: `src/lookup.rs` (new, behind
the feature `lookups`, which the statement crate's `host` feature turns on) records which
declarations a check looks up, and `Env::get_old_declar` in `src/env.rs` tells it, in a statement
that the guest's build compiles out. It is added at the end of an existing line, and the module's
declaration at the end of `src/lib.rs`, so no line of the guest's code moves. The host uses it to
give a leaf of a split proof only the declarations its checks look up.

A fifth change is to cost only: `src/util.rs` empties the per-call tables of `ExprCache` with
`reset_scratch_map` and `reset_scratch_set`, which drop a table that its last use left mostly empty
instead of clearing it. `clear` rewrites every control byte, and in the guest each 64 KiB of that is
8,192 rows of the memory-copy chip: after one large term, some 130 small calls to `inst` filled a
chunk. No result changes. `NANODA_PATCH` carries `exprcache-reset-v1` for it.

A sixth change is in `src/tc.rs`, where definitional equality meets two projections of the same
field, `a.i =?= b.i`. Lean's kernel and nanoda both settle it by lazily delta-unfolding `a` and
`b`, and both hand the structures over un-reduced (`whnf_core` leaves a projection alone when its
structure is not a constructor application). So when one structure is a beta redex of the other,
`(fun i => c i) t` against `c t`, the lazy loop unfolds the definition chain under `c` instead of
noticing that the two agree; nanoda meets this form on every `have h : T := v`, because its
`infer_let` substitutes `v` into the body where Lean's kernel keeps a let-bound variable of type
`T`. nanoda now compares the `whnf_core` forms of the two structures first: if they are the
same expression the projections are equal, otherwise it continues exactly as before
on the original structures. The shortcut returns `true` only where the old path, given enough
memory, proved the same equality, and it changes no whnf result; but a check that ran out of the
guest's heap on the old path can now finish, so what the guest accepts within its budget is not
the same, and `NANODA_PATCH` carries `proj-cheap-whnf-v1` as the architecture notes require of
any nanoda change. No unit test covers the shortcut (nanoda has no harness that builds a
definitional-equality problem by hand); it is covered by the declaration that motivated it,
`approxDoubleExt` of an elliptic-logarithms development, whose check took 2,486 MB of guest heap
before and 3.6 MB after, and by the statement crate's tests, whose every committed statement is
unchanged. The faithful fix is
in `infer_let`, which would stop producing the redex form; when that lands this shortcut can go.
