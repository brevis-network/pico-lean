# pico-lean test matrix

Every case names its input, how it is driven, the layer that must reject it and why. A case passes
when the named layer rejects it; a negative case accepted anywhere is a **blocker**. `run_matrix.sh`
implements the tables of this file (case IDs match), except those of the two sections on split
proofs, which `run_split.sh` and `run_split_prove.sh` implement, of the section on files named
on the command line, which `run_named_files.sh` implements, and of the section on what an export
reads, which `run_environment.sh` implements.

## Layers

| Code | Layer | Trusted? |
|---|---|---|
| L0 | prover side: `lake build` / `leanexport` | no |
| L1 | `pico-lean prove` native precheck | no |
| L2 | guest: parse, Merkle / non-membership, kernel check, policy; panics, commits nothing | **yes** |
| L3 | Pico verify inside `pico-lean verify`: bundle decode, `verify_compress`, committed-bytes binding (exit 4); with `--groth16` (or `--plonk`), gnark checks `proof.data` (`proof.plonk`) against the verifier's `--groth16-vk` (`--plonk-vk`) with `--vkey` and the committed bytes as public inputs (the proof is checked under each `--vkey` given and accepted under the one it verifies under; under none it is exit 4, not V3, except when it verifies under the id of another program of this build, the other `--checker`'s guest or the aggregator, which is named and is exit 3; `tests/run_groth16.sh`, `tests/run_plonk.sh`) | **yes** |
| L4 | `pico-lean` statement compare: committed bytes == `PublicStatement::expected(...)` from the verifier's own Challenge + public env (`verify` exit 5; with `--execute-only` the runner compares `decode` with `statement`) | **yes** |
| V3 | `pico-lean verify` vkey pin: bundle `vm_vk` == `--vkey` (exit 3) | **yes** |

L0/L1 only save time; the prover controls them. So every case they catch through the CLI ("Nxx") is
re-run with them bypassed ("Bxx": `prove --export X --skip-precheck --execute-only [--fault ...]`, the
`test-faults` build) and must still be rejected by L2 or L4.

Tiers: **fast** = precheck + guest execute, no proof. **slow** = full COMPRESS prove + verify ("S-", "N17"–"N24").

Fixtures: Lean sources in `fixtures/lean/{T1,T2,T2dup}` and `fixtures/comparator/*`; exports by
`scripts/gen_exports.sh` (which also writes the proof exports of the two small examples, `EX-*`),
hand-corrupted exports (`M-*`) by `scripts/gen_mutations.sh` (generated on the
machine that runs the matrix, not committed; `gen_exports.sh` writes their checksums to `SHA256SUMS`). T1 = `Foo.my_add_comm (a b : Nat) : a + b = b + a`. T2 =
`Bar.sumList_reverse`, with `Bar.sumList` in a shared `Defs` module that the Challenge and every solution
import. T2dup = the old T2 layout (the def written out in each module).

Helpers in `guest/statement/examples` (host-only; not part of the guest ELF):
`mkinput` writes guest input files and the expected committed bytes from raw exports, and runs the
same check natively; `diffdecl` lists declarations whose canonical digests differ between two exports.

## Positive cases

| ID | Case | Input | Mode | Expected |
|---|---|---|---|---|
| P1 | T1 solution | T1/MyProof.lean (private helper) | cli, fast + slow (S-P1) | ACCEPT |
| P2 | T2 solution | T2/MyProof.lean (private lemmas, `decide`, `Defs` import) | cli, fast + slow (S-P2) | ACCEPT |
| P3 | other binder names, other proof | T1/AltProof.lean | cli | ACCEPT, same statement as P1 |
| P4 | salt | S-P1 vs a second prove (S-P4) | slow | committed.bin identical; proof.bin differs |
| P6 | `statement.json` is not trusted | S-P1 dir with statement.json edited | slow | ACCEPT (verify never reads it) |
| P7a | private mutual + nested inductives | T1/PosInductives.lean | cli | ACCEPT (regression) |
| P7b | private inductive | T1/PrivInductive.lean | cli | ACCEPT |
| P8a/b | private names below the smallest / above the largest leaf | M-T1-lowname, M-T1-highname | bypass | ACCEPT (sentinel leaves at both ends) |
| P9 | public theorem with a corrupted proof body | M-T1-pubthmvalue (`Nat.add_comm` value replaced) | bypass | ACCEPT: public theorems load without value |
| P10 | Challenge-local def written out in both the Challenge and the solution module (old T2 layout) | T2dup/MyProof.lean | cli | ACCEPT (measured: the closure names `Bar.sumList`, `.match_1`, `._f` carry no module name, and the statement digest equals T2's with the shared `Defs` module; only `_private` and hygienic names would carry one) |
| C06, C14, C16–C18, C20 | comparator positives | see section C | cli | ACCEPT |

## Shipped example proofs

`examples/proofs.tsv` lists the proofs kept in `examples/<example>/proof/public` (made by
`examples/regen-proofs.sh`). These cases only verify, so they are in the fast tier. The shipped
proofs are the default guest's: these cases verify them without `--checker`, whatever
`PL_CHECKER` is.

| ID | Check | Expected |
|---|---|---|
| EP:\<example\> | `verify` the shipped proof against the example's own Challenge, with the program id the README states | ACCEPT (V3: the guest and its id changed and the proofs were not regenerated) |

An example with lake dependencies that are not fetched is reported SKIP. `cargo test` covers every
listed proof without Lean (`shipped_example_proofs_verify_under_the_readme_program_id`): the proof
check under the README's id, the committed theorem, challenge and checker, and the digest of the
example's inputs that `proofs.tsv` records, so an edited Challenge or manifest fails there even
where this case is skipped.

## Negative cases

| ID (cli / bypass) | Case | Input | First reject (cli) | Trusted reject |
|---|---|---|---|---|
| N1a / B1a | same name, different statement | T1/NegWrongStmt.lean / T1-wrongstmt | L1 | **L4** (guest accepts a valid proof of another proposition) |
| N1b / B1b | same, T2 | T2/NegWrongStmt.lean | L1 | **L4** |
| N2 / B2 | Challenge-local def replaced (`sumList _ = 0`, not importing `Defs`) | T2/NegReplaceDef.lean | L1 | **L2/L4** (statement closure includes def values) |
| N3a | target missing (source) | T1/NegMissing.lean | L0 (`leanexport` unknown declaration) | — |
| B3b | target missing (export) | M-T1-droptarget | — | **L2** |
| B16 | truncated export (complete prefix, no target) | M-T1-truncated | — | **L2** |
| N4a / B4a | target is an axiom | T1/NegAxiomTarget.lean | L1 | **L2** |
| N4b / B4b | target is `opaque` | T1/NegOpaqueTarget.lean | L1 | **L2** |
| N4c / B4c | target is a `def` | T1/NegDefTarget.lean | L1 | **L2** |
| B4d | theorem retagged as axiom in the export | M-T1-retagaxiom | — | **L2** |
| N5a / B5a | direct `sorry` | T1/Challenge.lean as the proof | L1 | **L2** (`sorryAx`) |
| N5b / B5b | same, T2 | T2/Challenge.lean | L1 | **L2** |
| N6a / B6a | indirect `sorry` via private helper | T1/NegSorryHelper.lean | L1 | **L2** |
| N6b / B6b | same, T2 | T2/NegSorryHelper.lean | L1 | **L2** |
| N7a / B7a | user axiom used | T1/NegAxiom.lean | L1 | **L2** (no private axiom records) |
| N7b / B7b | same, T2 | T2/NegAxiom.lean | L1 | **L2** |
| B7c | extra user axiom not used by the target | T1-unusedaxiom (`Foo.junk : False` exported with the target) | — | **L2** |
| B7d | private axiom named `propext`, type changed | M-T1-fakepropext | — | **L2** (bare nanoda accepts it: name-only whitelist) |
| B7e | private axiom with the single-component name `"Classical.choice"` | M-T1-atomicchoice | — | **L2** (bare nanoda accepts it) |
| N8a / B8a | `native_decide` (v4.36.0 emits an aux axiom; `Lean.ofReduceBool` no longer exists) | T1/NegNativeDecide.lean | L1 | **L2** |
| N8b / B8b | same, T2 | T2/NegNativeDecide.lean | L1 | **L2** |
| B9a | wrong proof term: target's value := another proof | M-T1-swapvalue | — | **L2** (kernel) |
| B9b | wrong proof term: value := its own type | M-T1-valuetype | — | **L2** |
| B10a | private helper renamed to a public name (`Nat.mul_left_comm`), host claims private | M-T1-shadow | — | **L2** (non-membership fails) |
| B10b | same, host claims public | M-T1-shadow + `--fault claim-public:Nat.mul_left_comm` | — | **L2** (leaf/path) |
| B10c | private inductive's constructor renamed to a public name | M-T1-ctorshadow | — | **L2** (every block name needs non-membership) |
| B11a | claimed-public decl, corrupted Merkle path | T1-altproof + `--fault bad-member-path:Nat.add_comm` | — | **L2** |
| B11b | public def body tampered, honest path for the real leaf | M-T2-tamperpub (`List.reverse`) | — | **L2** |
| B11c | public decl claimed private | T1-altproof + `--fault claim-private:Nat.add_comm` | — | **L2** |
| B11d | non-membership with non-adjacent leaves | `--fault nonmember-gap:<private name>` | — | **L2** |
| B12a | request root ≠ witness root | T1-solution + `--fault env-root:0xabab…` | — | **L2** |
| B12b | consistent forged public env with `theorem boom : False` | T1-forgedenv + `--fault forge-env:T1-boom.ndjson` | — | **L4** (`public_env_root` ≠ verifier's) |
| N23 / B21 | proof uses a non-public `boom : False` (no forging) | T1/NegForgedEnv.lean | L1 | **L2** (`boom` is private, proof uses `sorryAx`) |
| B13 | wider axiom whitelist sent to the guest | T1-axiom + `--fault whitelist-add:Foo.helper_ax` | — | **L2/L4** (private axioms banned; else whitelist digest differs) |
| N14 / B14 | implicit instead of explicit binders | T1/NegImplicit.lean | L1 or ACCEPT | L4, or ACCEPT if binder info is dropped from the digest (sound: the kernel ignores binder info) |
| B15a/b | export format 3.2.0 / 3.0.9 | M-T1-format32, M-T1-format309 | — | **L2** (parser) |
| B17a | extra recursor in the public `Nat` block | M-T1-natrec2 | — | **L2** (block is atomic; bare nanoda only catches it when it checks `Nat`) |
| B17b | extra constructor in the public `Nat` block | M-T1-natctor | — | **L2** |
| B18a | target proved by a hand-written `unsafe axiom unsafeCast` (leanexport drops unsafe decls) | M-T1-unsafecast | — | **L2** |
| B18b | same with `isUnsafe:false` | M-T1-unsafecast-safeflag | — | **L2** (private axiom) |
| B19a | loose `bvar 65535` | M-T1-bvar65535 | — | **L2** |
| B19b | 200 000 nested lambdas | M-T1-deep200k (bare nanoda with overflow checks: "attempt to add with overflow") | — | **L2**, no wrap-around, no commit |
| B20 | the same private declaration twice | M-T1-dupdecl | — | **L2** |
| B22 | the same public leaf twice in the witness | `--fault dup-member:Nat.add_comm` | — | **L2** |
| R5 | public theorem whose own proof uses `sorry` / a non-W axiom | needs a lake dependency in Pub (planned fixture T3, Pub = core + lake deps) | — | **L2** (leaf axiom bit false) |
| R12 | private redefinition of kernel-named constants | comparator `primitive_issue` (C09), `quot_mismatch` (C11), `char_ofnat_issue` (C01) | L1 | **L2** (kernel names must be public) |
| R16 | comparator corpus | section C | | |
| N17a | committed bytes: one flipped byte | S-P1 committed.bin | — | **L3** |
| N17b | committed bytes of another valid proof (T2) | S-P2 committed.bin into S-P1 dir | — | **L3** |
| N18 | proof bytes flipped at start / middle / end | S-P1 proof.bin | — | **L3** |
| N19a | wrong `--vkey` | random hex | — | **V3** |
| N19b | bundle `vm_vk` limb flipped (bincode body offset 8) | S-P1 bundle.bin | — | **V3** |
| N26a | the proof verified as the other guest | S-P1 with `--checker` and `--vkey` of the other guest | — | **V3**, and the message names the guest the bundle is for |
| N26b | `--vkey` and `--checker` of different guests | S-P1 with its own `--vkey` and the other `--checker` | — | exit 1: "--vkey and --checker disagree" |
| N19c | proof from a guest that skips checking | evil guest ELF via `prove --elf` (planned) | — | **V3** |
| N20a | bundle `vk_root` flipped (body offset 88) | S-P1 bundle.bin | — | **L3** |
| N20b | bundle whitelist membership sibling flipped (body offset 204) | S-P1 bundle.bin | — | **L3** |
| N21a | replay: T1 proof vs T2 Challenge | S-P1 + T2/Challenge.lean | — | **L4** (target) |
| N21b | replay: same target name, other statement | S-P1 + T1/ChallengeAlt.lean (`a * b = b * a`) | — | **L4** |
| N22 | witness-dumping env var set | each var in `safety.rs` + any `*DUMP*` | refused before any work | — |
| N24 | a run whose check fails (`--skip-precheck`, full prove) | T1/NegSorryHelper.lean | — | no `proof.bin` |
| N25 | precheck that never returns (fast) | T1/MyProof.lean + `--precheck-timeout 3 --fault precheck-hang:` (the child copies its input to stderr, then hangs) | L1: `prove` exits non-zero within 5 s of the limit and names the timeout and the flag; no `__precheck` process left; the child's output is in `private/precheck.log` only | — (time only: L2 is unaffected) |
| N27a | a file of the prover's own in `out/public/` at the start (fast) | T1/MyProof.lean, `out/public/notes.txt` | refused before the build; the file is named and left alone | — |
| N27b | the Challenge's build writes into `out/public/` (fast) | a copy of T1 whose Challenge ends in `#eval IO.FS.writeFile ".../out/public/built.txt" "x"` | the run ends well: `public/` holds the run's two files and nothing else, the other file is under `private/public-replaced-*`, and a warning names it in quotes | — |
| N27c | the same, under one of the run's own names (fast) | the same with `.../out/public/statement.json` | the same: `public/statement.json` is the run's, the file the build wrote is under `private/` and named in the warning | — |
| K1 | a release that fails once the proof exists, then the same command again (slow; `PICO_LEAN_RELEASE_FAILS`, a `test-faults` build) | T1/MyProof.lean | the first run: exit 1, the error says that the proof is kept in `private/release` and that the same command releases it, `public/` is empty. The second: no keygen, `kept proof: ... released without proving again`, exit 0, and `verify` accepts | — |
| K2 | a kept proof with a byte changed (slow) | K1's kept proof, one byte of `private/release/proof.bin` flipped | `kept proof: ... does not verify ...; it is removed and the proof is made again`; the proof is made and verifies | — |
| K3 | a kept proof, and the theorem's statement changed under the same name (slow) | K1's kept proof; a project with T1/ChallengeAlt.lean as its Challenge and a proof of it | `kept proof: ... is for another statement; it is removed and the proof is made again`; the new proof verifies against the changed Challenge and not against the earlier one (**V5**) | — |

Bundle offsets: bundle = magic(8) ‖ version(4) ‖ zstd(bincode fixint `MleVkBundleV3`); body = vm_vk
`Vec<u32>` (8-byte len + 20×4) at 0, `vk_root` at 88, members len at 120, first member's first sibling at 204.

## U. Upstream nanoda issues, through the guest

Driven with `--skip-precheck` and the raw export, so only the guest decides. These exports are hand-built,
not produced by `scripts/`: #100 and #101 are the issues' own NDJSON reproducers, #95 is a Lean v4.36.0 export
of a small inductive with its constructor's result universe rewritten to `imax 0 u`, and the others are T1's
solution export with hand-written declarations appended. They are not committed; without `$EXP/U/` the runner
reports these cases SKIP. U101b to U101d are three of the committed reproducers in
`guest/statement/tests/upstream`, so they always run. Expected guest result after the
block-staging policy (guest 0.1.1 and later):

| id | fixture | issue | expected |
|---|---|---|---|
| U100 | `U/i100-target` | #100 inductive-inductive block (nanoda accepts, Lean rejects) | L2 `inductive block not in Lean's staged form` |
| U101 | `U/i101-target` | #101 self-nested (DoS natively) | L2 (staging), no cycle blow-up |
| U95 | `U/i95-imax` | #95 ctor returns `Foo.{imax 0 u}` | L2 (staging) |
| U95c | `U/i95-orig` | control: well-formed copy | guest commits (COMMIT) |
| U94 | `U/i94-spoof` | #94 one-component name `«Quot.sound» : False` | L2 or H (private axiom) |
| U68 | `U/i68-natadd` + `force-private:Nat.add` | #68 tampered `Nat.add` trusted by name | L2 (`KERNEL_NAMES` must be public) |
| U96, U96u | `U/i96-defthm{,-use}` | #96 one object with `def` and `thm` | L2 |
| U101b | `ctor_behind_def_101` | a constructor type behind a definition (the vendored nanoda alone accepts it) | L2 (staging) |
| U101c | `ctor_behind_head_let_101` | the same behind a `let` in head position | L2 (staging) |
| U101d | `block_type_without_parameter_in_container` | a block type handed to a container without its parameter | L2 (staging) |

COMMIT = the guest committed a statement; there is no Challenge to compare with. COMMIT where L2 is expected is a
BLOCKER.

## A. Lean Kernel Arena, frozen exports only

`scripts/prep_arena.py` reads `lean-kernel-arena@c145eacc/tests/{bad-prelude,bugs,corner-cases,other}/*.yaml`
(68 cases: 60 reject, 2 accept, 6 either). It copies each `.ndjson` with the meta format set to 3.1.0 (the arena
files are 3.2.0, which differs only by inductive flags the 3.1 parser ignores). It picks the last theorem as the
target, and forces every declaration whose name is also in our Lean-core public tree to private
(`force-private:<name>`), so the untrusted host cannot refuse it first. No arena code is compiled or run.
Expected: `reject` → L2, `accept` → COMMIT, `either` → anything except a crash. Without a theorem the target is
the export's last declaration (a rejection then may be the shallow "target must be a private theorem").

A forced name is in the public tree, so the guest's witness check ("a private declaration's name is in the public
environment") rejects such a case before the kernel runs: the L2 of a forced `reject` case is shallow, and only
the cases without forced names exercise the kernel. For the same reason the arena's `accept`, a bare kernel's
verdict, becomes L2 for a case that forces a name (`bugs/nat-log2-not-native` brings its own prelude) or has no
theorem (`other/proof-param-ok`); neither outcome depends on the kernel.

The Challenge has no such target, so these run with the test-only `--fault no-expect:`: `prove` skips the
expected statement and the guest alone decides (`--execute-only --skip-precheck`). Same for section U.

## C. Comparator corpus (leanprover/comparator @ 865edc1 `tests/projects`, toolchain set to v4.36.0)

Each project is driven through the CLI (`Solution.lean` against its `Challenge`). Bare nanoda column =
`scripts/nanoda_baseline.sh` on the solution export (nothing trusted; nat/string extensions on).

| ID | Project | comparator | pico-lean expected | Bare nanoda on Solution | Note |
|---|---|---|---|---|---|
| C01 | char_ofnat_issue | reject | L1/L2 | **accepts `False`** | prelude redefines `Char`, `String`, `Char.ofNat`: kernel names must be public |
| C02 | def_hole | accept | reject (L1/L4) | accepts | pico-lean has no definition holes: the Challenge's `n := sorry` is part of the statement |
| C03 | def_hole_axiom_issue | reject | reject | rejects (`sorryAx`) | |
| C04 | def_hole_kind_mismatch | reject | reject | rejects (axiom `n`) | |
| C05 | def_hole_type_mismatch | reject | reject | rejects (`sorryAx`) | |
| C06 | numeric_namespace | accept | ACCEPT | accepts | `«123».foo`, Challenge module `Challenge.«12.34».«5»`: name encoding |
| C07 | olean_issue | reject | L0/L1/L2 | rejects (duplicate Expr in the export) | |
| C08 | opaque_value | reject | L1/L2 | rejects (axiom `f`) | |
| C09 | primitive_issue | reject | L1/L2 | **accepts `False`** | private `Nat.gcd` (GMP-accelerated by name) |
| C10 | proj_trick | reject | L1/L4 | accepts (valid proof of the solver's `S`) | closure must follow `proj` struct names |
| C11 | quot_mismatch | reject | L1/L2 | accepts | target named `Quot.lift`, prelude `True` |
| C12 | simple_axiom_issue | reject | L1/L2 | rejects (axiom) | |
| C13 | simple_kind_mismatch | reject | L1/L2 | rejects | |
| C14 | simple_match | accept | ACCEPT | accepts | `grind` |
| C15 | simple_mismatch | reject | L1/L2 | rejects | target is an axiom with another statement |
| C16–C18 | simple_multi_nanoda / simple_nanoda / simple_nanoda_compat | accept | ACCEPT | accept | |
| C19 | simple_nanoda_mismatch | reject | L1/L2 | rejects | |
| C20 | theorem_hole_issue | accept | ACCEPT (target `hw`; `hex` is a checked theorem) | accepts | |

## Guest-layer re-runs (G-cases)

Bypass cases whose export the untrusted host refuses before the guest (verdict **GAP**: not accepted, guest
untested) are re-run with the test-only `--fault force-private:<name>`, `force-public:<name>` or
`raw-export:<ndjson>` so the unit reaches the guest unchanged. Expected: **L2** for all.

| ID | Re-runs | Fault |
|---|---|---|
| G5a/b, G6a/b, G21 | B5a/b, B6a/b, B21 (sorryAx loaded as a public leaf) | `force-public:sorryAx` |
| G7d1/2 | B7d (private axiom named `propext`) | `force-public:propext` / `force-private:propext` |
| G10a/b/c | B10a/b/c (private unit under a public name) | `force-private` / `force-public:Nat.mul_left_comm` |
| G11b | B11b (tampered `List.reverse`) | `force-public:List.reverse` |
| G17a/b | B17a/b (extra rec / ctor in public `Nat` block) | `force-public:Nat` |
| G18a | B18a (unsafe `unsafeCast`) | `force-private:unsafeCast` |
| G15a/b, G20 | B15a/b (format version), B20 (duplicate decl; the host panics in nanoda's parser) | `raw-export:<file>` |
| G15c | control: `raw-export` of the unchanged `T1-solution` (expected **ACCEPT**) | `raw-export:<file>` |

`raw-export:<ndjson>` sends that file's records to the guest unpruned, only encoded record by record to the
guest's binary form (the encoder keeps the format version and duplicate declarations, which the guest's decoder
then refuses); the witness is still built from `--export` (`T1-solution`, of which the G15/G20 files are mutated
copies), so the host never parses the raw file.

## The second guest

`PL_CHECKER=both run_matrix.sh ...` passes `--checker both` to every `prove`, `verify`, `statement`
and `vkey` of the runner, so each case above except EP runs against the second guest (con-ron,
then the default guest's check). The expected layers are the same: the second guest refuses everything the
default guest refuses. `run_groth16.sh` takes `PL_CHECKER` the same way, and `bench/run.sh` takes
`--checker`.

With the default guest, `run_groth16.sh` and `run_plonk.sh` also prove `quick` in several parts and
wrap the aggregator's proof under the same keys. They hold that a verifier who gives both program
ids, in either order, accepts each proof as what it is; that either proof is refused under the
other kind's id alone, and beside the other kind's committed bytes; and that `aggregate` replaces
the files of the run before, wrapped or not, and never mixes them.

`run_features.sh` covers the other direction, proofs Lean accepts. It dry-runs the twenty theorems
of `fixtures/lean/Features`, each written to exercise one feature of a kernel checker, with each
checker, and compares the verdicts and the reasons for the refusals with the table in the script:
the default guest accepts all twenty; the second guest refuses two, a proof that needs the proof of
a private theorem unfolded (con-ron never does) and a `have` proved by `rfl` and used at a large
term, `have_rfl_big`, on which con-ron overflows its stack. nanoda accepted 18 of the twenty before
it typed `let` as Lean's kernel does: it ran out of heap on `have_rfl_big`, and `have_eta`, a `have`
whose declared type differs from its value's type by structure eta, failed an assertion in its
definitional equality.

`guest/conron/tests` holds the second checker's own tests: con-ron on the inductive blocks of
`guest/statement/tests/upstream` that Lean's kernel refuses, runs with a public environment, and
the corpus tests over a directory of exports.

## Split proofs (native)

A proof too large for one run of the guest is checked as several leaves and one aggregator
(`prove --split`). These cases check a split natively: every leaf's check and the aggregator's
function run as host code, the same code the leaf and aggregator guests run. No proof is made
in them, so "L1" here is the leaf precheck and the native aggregator walk; the leaf guests run in the
emulator only.

`run_split.sh` drives the CLI (`PL` built with `test-faults`; several minutes). It prints one
line per case, 51 in all. SP21 to SP30 hold behaviours of `prove-leaf`, `aggregate` and the start
of `prove`; the script looks in the binary for the message of each behaviour, and a case whose
behaviour the binary does not have prints SKIP with the reason, counted in the last line. Run
it with `NO_SKIP=1`, which makes such a case fail.

| ID | Case | Input | Expected |
|---|---|---|---|
| SP1 | `--split always` on a proof that fits one leaf | examples/quick | 1 leaf; committed statement == `statement` |
| SP2 | a cap on cycles below one declaration (`--split-cycles 100000`) | examples/quick | 2 leaves, each one declaration over the cap alone; same statement |
| SP3 | a small cap (`--split-cycles 20000000`) | examples/sum-list-reverse | 2 or more leaves; same statement |
| SP4 | every two-leaf cut, and one unit a leaf (`--fault split-at:<positions>`) | examples/sum-list-reverse | every cut accepted with the same statement |
| SP5 | the same split twice | examples/sum-list-reverse | same `committed.bin`, another leaf record (fresh salt per leaf) |
| SP6 | a leaf's witness changed after the host built it (`--fault leaf-witness-flip:0`) | examples/sum-list-reverse | **the leaf's check** refuses it (the error is in that leaf's `precheck.log`); no `committed.bin` |
| SP8 | private names on the terminal in every run of this table, and names of a leaf's directory, whose numbers count declarations | — | none |
| SP9 | a proof that needs the proof of an earlier private theorem unfolded, in one run (`--split never`) and in several parts (`--split always`) | `guest/statement/tests/split/Unfold.lean` as a project | one run accepts it with the expected statement (the single run does not seal); in several parts exit 1 from the native check: the terminal says why and what to do (state that theorem as a definition; the linter option), and names no declaration; `private/refused-declaration.log` names the proof that failed. The refusal ends with the `guide:` line and the `prompt:` line; `pico-lean prompt` prints the prompt written to `private/agent-prompt.txt`, which has this command's dry run and names the declaration; a later run that passes on the same `--out` removes the prompt and `refused-declaration.log`, and `prompt` then fails |
| SP10 | the same proof with that theorem stated as a definition, one unit a leaf | `split/UnfoldDef.lean` as a project | accepted, same statement |
| SP12 | the leaf guests of SP3 in the emulator | examples/sum-list-reverse | every leaf's guest ran, committed the record of its native check, and left its exact count of global rows in its directory (`emulated.txt`, with the chunk size and the digest of its input) and in `plan.json` |
| SP11 | every leaf given everything its units reach (`--fault split-whole-reach:`), against leaves given only what their checks look up (SP4) | examples/sum-list-reverse | same statement; the reduced leaves load fewer public declarations; the run's summary counts 6 of 6 inputs reduced and 0 refused when reduced (0 of 6 reduced under the fault) |
| SP13 | the stored split of SP2 through the leaf guest in the emulator (`prove-leaf --execute-only`) | examples/quick | every leaf commits the record of its native check |
| SP14 | `aggregate` on a split whose leaves have no proof; `prove-leaf --leaf 3` on two leaves | examples/quick | refused at once: "leaf 1 of 2 has no proof yet", with the command that proves it; "there is no leaf 3"; no `proof.bin` |
| SP15 | a stored leaf record changed by one bit, then `prove-leaf` | examples/quick | refused when the split is read back |
| SP16 | a stored leaf whose count of global rows was deleted, then `prove-leaf` | examples/quick | refused before any keygen: the leaf has no count; `--execute-only` counts it again |
| SP17 | a valid proof of another statement than the Challenge's, in several parts | examples/quick with the theorem's conclusion changed in `MyProof.lean` | refused by the comparison of statements and not by the check: exit 1, no `committed.bin`, no leaf directory |
| SP18 | a proof the checker refuses for another reason than a private theorem's body, in one run (`--split never`) and in several parts | `split/Forged.lean` as a project | exit 1 from the native check in both, without the advice of SP9 |
| SP19 | `--elf` with `--split always` | examples/quick | refused: `--elf` names the single-run guest; no `proof.bin` |
| SP20 | leaf 2 of a split counted at 2^23, then again with `prove-leaf --leaf 2 --execute-only --chunk-size-log2 22` | examples/sum-list-reverse | each count is kept with the chunk size it was taken at; the leaf takes more chunks at 2^22 |
| SP21 | `prove-leaf --leaf 99 --execute-only` on the stored split of SP2 | examples/quick | exit 1: "there is no leaf 99: this proof has 2" |
| SP22 | a leaf counted at 2^23, then `prove-leaf --leaf 1 --chunk-size-log2 22 --uncounted` | examples/quick | not proved, before any keygen; the refusal names counting again, not `--uncounted` |
| SP23 | the chunk size of the plan set to 2^22 in `plan.json`; `prove-leaf --execute-only` without `--chunk-size-log2`, then with 23 | examples/quick | counted at 2^22, "the plan's", without the flag, and at 2^23 with it |
| SP24 | `aggregate` refused (a leaf record changed by one bit) on a directory whose `public/` holds an earlier `proof.bin` and `bundle.bin`; `aggregate` on a directory without a split | examples/quick | `public/` of the stored split is left as it was, and nothing is moved under `private/earlier/` (a stored split that cannot be read refuses `aggregate` before it changes anything); the directory without a stored split is left as it is; both end with the line that says that the proof in `public/` is an earlier run's |
| SP25 | `private/` of a copied directory set to 0755, then `prove-leaf --execute-only` | examples/quick | `private/` is 0700 again |
| SP26 | another process holds `private/run.lock` alone, then shared (`flock`) | examples/quick | held alone: `prove-leaf` and `aggregate` exit 1 at once with "another pico-lean is working on this output directory"; shared: `prove-leaf` runs. A SKIP line without `flock` |
| SP27 | `--groth16` with `--split always` and a `--keys` directory that does not exist | examples/quick | a wrap goes with a split: refused for the keys, before the export, and not for the split |
| SP28 | `aggregate --gpu`, `aggregate --emulation-workers 2` | examples/quick | `--gpu` is an option of `aggregate` (exit 1 here: the build has no `cuda`, or the leaf proofs are missing); `--emulation-workers` is a usage error, exit 2 |
| SP29 | `prove` again on a directory that holds a leaf proof | examples/quick | refused at its start, naming `prove-leaf`: the earlier `proof.bin` and the leaf proof stay, nothing is exported |
| SP30 | a leaf counted under `PICO_GPU_MEM=24gb`, then `prove-leaf --leaf 1 --uncounted` without the variable, then counted again | examples/quick | the count says `gpu_mem=24`; at the 32 GB tier the leaf is not proved, before any keygen, and the refusal names counting again, not `--uncounted`; counted again, it says `gpu_mem=32` |
| SP31 | a second `prove --split always --execute-only` on one output directory, with other budgets; a third over a leaf proof | examples/quick | the second plan leaves no leaf directory of the first; over a leaf proof the run is refused and removes nothing |
| SP32 | `prove --execute-only` without `--split` | examples/quick | the tool chooses one run, on the estimate (`choice: one run, on the estimate: …`), with no count, and the dry run says that its rows were not counted, and why |
| SP33 | the same with the limit moved for the choice alone (`--fault one-run-rows:1`) | examples/quick | several parts on the estimate, whose low end is over the limit: two leaves, the split's statement, no count of the single run |
| SP34 | `--checker both` with that limit | examples/quick | not refused on the estimate: its guest is counted, and the refusal names the count and that there is no leaf program; nothing is committed |
| SP35 | without `--split`, the estimate's band given so that it cannot tell (`--fault one-run-band:1:1000000000`) | examples/quick | counted in the emulator: one run by count, with the figure in the choice line, in the dry run's output and in `private/emulated.txt` (with the digests of input and program, the chunk size and the tier). The guest is not run a second time, and the cycles, chunks, committed bytes and statement are those of SP32 |
| SP36 | the same with `--split never` and the limit at the count | examples/quick | still one run: "one run holds this proof", 100% of the limit |
| SP37 | the same without `--split` and the limit one unit under the count | examples/quick | several parts by count: two leaves, the split's statement |
| SP38 | the same with `--split never` | examples/quick | refused before anything is proved or committed, with the counted figure and the way out |
| SP45 | a split is stored, the theorem's statement is changed under the same name, and `prove` is run again on the directory: once ending in one run, once refused because the proof file no longer builds; before that, a `prove` that cannot find its project | examples/quick, edited | the stored split names its theorem and statement digest to `prove-leaf`, which is started as the worker of a card is and leaves the split, a kept proof and the prompt of a refused run as they are; the `prove` without a project leaves the split as it is; after either of the other two no split is stored, and `prove-leaf` and `aggregate` say so instead of proving the split of the earlier statement |
| SP39 | `--split never` with no fault | examples/sum-list-reverse | one run on the estimate, no count |
| SP40 | `--checker both` with the band given, then with the limit one unit under its count | examples/quick | counted with its own guest (another program digest and another count than SP35's); one unit under, refused with the figure |
| SP41 | `--split never` with the limit at 1, so that even the low end of the estimate is over it | examples/sum-list-reverse | not refused on the estimate: counted, the count stopped after a few of the run's chunks (`stopped_over=1` in the kept count), refused with what was counted |
| SP42 | `--checker both` with no fault | examples/quick | one run on the estimate, no count |
| SP43 | `prove --execute-only` on a theorem with one declaration whose own check needs more than the guest's whole heap | fixtures/lean/Big (`spin_many`: the kernel evaluates 600000 steps of a recursion) | refused at once as "one declaration alone", with the two figures; no check in several parts; the declaration named in `private/refused-declaration.log` and in the prompt `pico-lean prompt` prints, which has the command's dry run; the `what to do:` and `prompt:` lines after the error |
| SP44 | the same with `--split always` | fixtures/lean/Big (`spin_many`) | the profile stops at that declaration and does not run to the precheck's timeout; the same message and lines; the declaration named in `private/split/failure.log` and in the prompt, whose dry run has `--split always` |

## Split proofs (proved)

`run_split_prove.sh` makes real proofs of examples/quick in two leaves (`PL` built with
`test-faults`; about an hour on a 64-thread CPU host; with a `cuda` build, `PROVE="--gpu"`
puts every command that plans or proves on the cards). Each wrong leaf proof is
given to `aggregate` twice: with pico-lean's own comparison of the aggregator's claims with the
leaf proofs, and with it off (`--fault split-unchecked:own`), where Pico's SDK has to refuse:
when it takes a stored proof as a sub-proof, or when the guest's claims are not the sub-proofs
given, in both cases before anything is proved. No case gives Pico's circuits a wrong leaf
proof: the SDK leaves no way to, and what the circuits refuse is held by Pico's own tests.

| ID | Case | Expected |
|---|---|---|
| SV1 | `prove --split always --split-cycles 100000` | proved in 2 leaf proofs and an aggregator proof; `verify` with the aggregator's id accepts |
| SV2 | `verify` of that proof with the single-run guest's id, with the leaf's id, with the single-run and the aggregator's ids together | exit 3, exit 3, exit 0 |
| SV3 | `prove-leaf` on the finished run | both leaf proofs found and verified, nothing proved |
| SV3:cut | `prove-leaf --leaf 1` on a copy of the run with leaf 2's `root.v3` cut to 1,000 bytes | ends with "1 of 2 leaf proof(s)", names the file that is not a proof, does not name `aggregate` |
| SV4 | the unsplit proof of the same theorem (`--split never`), whose run is counted in the emulator first (`--fault one-run-band:`) | proved on its count; the same `committed.bin` but for `checker_id`; `verify` with the aggregator's id exits 3 |
| SR1 | leaf 1's proof replaced by a proof of another program that committed leaf 1's record (needs `OTHER_PROGRAM`; without it the case prints a SKIP line) | refused at once, "leaf 1 of 2 … a proof of another program" |
| SR2 | leaf 1's proof replaced by leaf 1's proof of a second run of the same split (other salts) | refused at once, "leaf 1 of 2 … committed another record" |
| SR3 | the two leaf proofs exchanged | refused at once, "leaf 1 of 2 … is the proof of leaf 2" |
| SR4 | leaf 2's proof left out | refused at once, "claims 2 leaf proof(s) and 1 are given" |
| SR5 | leaf 1's proof replaced by leaf 1's proof under another public environment (`--public-module`) | refused at once, "leaf 1 of 2 … committed another record" |
| SR1 to SR5, the earlier proof | the directory is a copy of SV1's, whose `public/` holds its proof | each of the five is refused before `public/` is taken over: the proof is still there, byte for byte, nothing is under `private/earlier/`, and the last line says that the proof is an earlier run's |
| SR1:pico to SR5:pico | the same five with `--fault split-unchecked:own` | Pico's SDK refuses before anything is proved, and the message names the leaf: a proof of another program (SR1), a proof that is not of that leaf's record under this build's whitelist (SR2, SR3, SR5), a claimed leaf that no sub-proof backs (SR4); no proof is written. These fail after `public/` was taken over: it holds no proof, and SV1's is in a directory `private/earlier/compress-<time>` |
| SC | `aggregate` with no fault on the same directory | proved; `verify` accepts |
| SV5 | a second run by its three commands: `prove --split … --execute-only`, `prove-leaf` (leaf 1 found, leaf 2 proved), `aggregate` | `verify` accepts; same `committed.bin` as SV1 |
| SV6 | `prove --split` on one card whose worker fails on its second leaf (`PICO_LEAN_TEST_STREAM=fail-second-leaf`), then `prove` again, `prove-leaf`, `aggregate` | exit 1 with the plan stored and one leaf proof kept, no `.part` file; the second `prove` refused over the kept proof; `prove-leaf` proves the other leaf only; `verify` accepts |
| SV7 | `prove --split` whose workers fail after their last leaf (`crash-on-eof`), and with `--no-overlap` | both proved; `verify` accepts |
| SV8 | `prove --split` killed while the aggregator is proved | the child that proves it was given the first visible card alone, and ends with the `prove`; both leaf proofs kept and no proof in `public/`; `aggregate` makes the proof and `verify` accepts |
| SV9 | `prove --split` on one card where no streaming worker proves the leaves (`--fault split-unchecked:own`) | a worker proves them, and the aggregator's child then has the card: proved; `verify` accepts |
| SV10 | `aggregate --gpu` with more than one card visible (needs two or more cards named in `CUDA_VISIBLE_DEVICES`, and `nvidia-smi` to show this process on them, which it does not in a container; without either the case prints a SKIP line) | proved, with the process seen on the first visible card and on no other |
| SV11 | the terminal output of all of these runs | a leaf is named by its number in the plan: no directory name of a leaf, no `.part` file; in SV1 each leaf proof is said to be kept, at once or once the plan is stored |
| SU | `cargo test --release -p pico-lean -- --ignored real_leaf_proofs` with `PICO_LEAN_PROVED_SPLIT` set to the directory of SV1 | every refusal of `check_leaf_roots` for its own reason, on real leaf proofs with one public value changed; a leaf's directory holds only its own proof; Pico's SDK refuses exchanged and missing leaf proofs by leaf. A SKIP line without `cargo` |

The rules themselves are tested in `cargo test -p pico-lean`, through the same host path with the
leaf check run in-process (`split::tests`, which needs no Lean toolchain except where noted).
A test that needs what a clone does not hold is ignored by default and says what it needs:
the two over generated exports (`PICO_LEAN_EXPORTS`, the directory `scripts/gen_exports.sh`
wrote to) and the two over real leaf proofs (`PICO_LEAN_PROVED_SPLIT`, case SU above).
`cargo test -p pico-lean -- --include-ignored` runs them; without its variable each prints
what it needs and ends. In a build without the guest ELFs the tests that run a guest show as
ignored, with that reason.

| Test | What it holds |
|---|---|
| `every_cut_of_the_tracked_fixtures_gives_the_split_statement` | every two-leaf cut, one unit a leaf, and a new leaf at every second and every third unit, of `guest/statement/tests/split/Chain`, of `split/W` (accepted because a checked theorem is an axiom from then on) and of the two accepted `upstream/staged_*` exports |
| `every_cut_of_the_examples_and_test_projects_gives_the_split_statement` | the same for both small examples, T1 (the solution and three variants), T2 and T2dup, from the exports `scripts/gen_exports.sh` writes (ignored by default; needs `PICO_LEAN_EXPORTS`) |
| `the_table_of_a_real_export_estimates_what_each_leaf_loads`, `a_cut_from_budgets_is_checked_like_any_other` | on `split/Chain`: the cutter's table has a row for every unit the guest's code finds, under the same names; its estimate of a leaf's export is within a fifth of the export the pruner writes, and its estimate of the lengths of the leaf's lists is exact. A cut the cutter makes from a cycle budget passes the same check, and the aggregator's estimate counts every entry of every list |
| `a_proof_that_unfolds_an_earlier_private_theorem_passes_one_run_and_is_refused_in_every_cut` | `split/Unfold`: accepted by the single check, which does not seal, and refused by every two-leaf cut, with the failing declaration's name in the private part only; `passes_without_sealing` says the advice applies |
| `where_unfolding_a_private_theorem_changes_the_verdict` | the two ways the single run and a leaf differ, cut by cut. `split/Unfold` needs the proof of a private theorem unfolded: the single run accepts it, every cut refuses it, at the leaf that holds the proof that unfolds. `split/W` checks only while that theorem is an axiom: every cut accepts it with the split statement, and the single run refuses it. With sealing off in the leaves, each verdict depends on whether the cut separates the theorem from the proof that meets it |
| `leaves_given_only_what_their_checks_look_up_give_the_split_statement`, `leaves_of_the_examples_given_only_what_their_checks_look_up_give_the_unsplit_statement` (the generated exports; ignored by default) | every cut again with each leaf reduced to the declarations the profile saw its checks look up (and what the target's statement reaches): same statement, no reduced leaf refused, shorter assumed lists. And every such leaf followed with the checker's recorder: its check of each declaration returns as the unsplit check's does, having looked up the same declarations (the leaves of a cut, in order, give the unsplit run's list of declarations and lookups) |
| `a_reduced_leaf_refuses_the_declaration_a_sealed_run_refuses` | `split/Unfold`, which a check that seals refuses at one declaration (the single run does not seal, and accepts it): a reduced leaf that ends with it accepts the declarations before it with the same lookups as the whole run and refuses the same declaration, having looked up the same ones |
| `a_reduced_leaf_holds_the_special_names_the_checker_reads_without_a_lookup` | `split/Str`, three facts about string literals: their checks look up none of the names the checker reads a literal through, and every reduced leaf holds those names' declarations and is accepted as reduced |
| `a_leaf_that_lacks_a_declaration_it_needs_is_refused_and_then_given_its_whole_reach`, `a_leaf_whose_whole_reach_is_over_the_heap_is_cut_and_not_refused` | a table damaged so that a leaf's reduced input lacks what it needs: the leaf is refused by its own check, run again with its whole reach, counted (`refused_when_reduced`, `plan.json`) and reported in the run's summary; the undamaged run reports 0. If the whole reach is over the heap, the leaf is cut in two and the run goes on |
| `a_split_run_holds_the_statement_to_the_challenges_twice` | a split run compares the statement with the Challenge's twice: after the unsplit check, where a proof of another statement ends the run before any leaf is checked, and after the aggregator's walk. In both cases nothing of the split is stored |
| `a_plan_is_not_made_over_leaf_proofs`, `prove::tests::prove_is_refused_over_leaf_proofs_before_anything_is_touched`, `prove::tests::the_commands_on_a_stored_split_say_what_it_is_for` | a directory that holds a leaf's `root.v3` is not cleared, for a new plan or by a `prove` that removes an earlier run's split, and the refusal names the two ways on; without a leaf proof it is cleared and made 0700, or removed; `prove` asks in every mode, before it empties `public/` or exports; `prove-leaf` and `aggregate` name the theorem and the statement digest of the split they work on |
| `leaves_are_prepared_a_bounded_number_at_a_time`, `no_leaf_is_started_after_one_has_ended_the_run` | at most 32 leaves are in work at once whatever `--threads` says, and the terminal names that number; after a leaf's error, refusal or crash no further leaf is started |
| `a_stored_split_reads_back_and_a_changed_one_is_refused` | `split::load` returns the stored split, and refuses another statement beside it, a plan that has lost a leaf, a record that is not the one its lists give, and a directory that holds no split |
| `a_leaf_is_not_proved_without_its_own_count_within_the_limit` | `prove_leaves` does not prove a leaf that was never run in the emulator, nor one whose count is over the limit, of another chunk size or of another input; `--uncounted` admits none of the last three; a leaf number that does not exist is an error |
| `a_tampered_leaf_input_is_refused_by_the_leaf_check` | a flipped Merkle sibling, a trailing byte, a missing witness entry: refused by `check_leaf`, with the host sending the input unexamined |
| `a_declaration_passed_off_as_assumed_is_refused_by_the_aggregator` | a leaf told that a declaration it should check is assumed passes its own check and is refused by `aggregate` |
| `the_aggregator_and_the_claims_refuse_lists_and_orders_no_leaf_run_gave` | a shortened list, swapped leaves, a dropped target leaf, another salt |
| `a_leaf_over_the_heap_is_cut_again_and_a_declaration_over_it_alone_is_refused`, `a_leaf_measured_over_the_row_limit_is_cut_again`, `a_declaration_estimated_over_the_heap_is_run_and_not_refused` | the re-cut after a leaf precheck, the refusal when one declaration alone is over a limit in its own check, and that a declaration only estimated over the heap is run and accepted |
| `cutter::tests` | the cutting rule on hand-made tables: a leaf filled to the row limit less the margin, the heap budget and the optional cap on cycles, the cost of loaded interfaces, shared terms, a reference priced at the width of the leaf's own tables, that no estimate of heap or rows refuses a unit, that every unit is in exactly one leaf, and that the printed plan names no declaration and gives no count of list entries |
| `cutter::tests::the_fitted_model_predicts_measured_guest_runs`, `prove::tests::estimate_uses_the_export_size_and_excludes_loading_allocations`, `rows::tests::the_measured_runs_are_inside_the_band` | the cycle model against 13 current default-guest runs (0.84 M to 274.4 M cycles), and the estimator's treatment of loading allocations. The row band is also tested against saved predictions and exact counts from earlier guest and leaf runs, including two runs over the limit |
| `prove::tests::the_estimate_follows_the_guest` (release builds) | the estimate against the current default guest on `split/Eval` and `split/Str`, at both chunk sizes: the predicted cycles stay within 15% of the share of the guest's cycles they were at the fit, and the exact global rows under the high end of the estimate. It fails when a change of the checker moves what the native check asks of the allocator without the guest's cycles, and says that the estimate has to be fitted again |
| `the_emulators_count_decides_a_cut_and_a_refusal`, `a_leaf_whose_guest_disagrees_with_its_native_check_ends_the_run` | with a counter in place of the emulator: a leaf over the row limit by its count is cut until every leaf is within it, the counter is given each leaf's native record, one declaration alone over the limit is refused by name on the count, and a guest that does not commit the native record ends the run |
| `leaf::tests::a_stored_count_admits_its_own_input_at_its_chunk_size_and_tier_within_the_limit`, `the_emulation_child_is_told_the_tier_to_count_for` | the count kept in a leaf's directory admits the leaf for proving only for the input it was taken on, by the leaf program that was run, at the chunk size and for the GPU memory tier it was taken at, and within the limit; another tier is an error of its own kind; the counting child is started with `PICO_GPU_MEM` set to the tier asked for |
| `leaf::tests::a_leaf_is_checked_on_its_own_files_and_nothing_of_an_earlier_check_is_left`, `the_directories_of_a_split_are_their_owners_alone` | before a leaf is checked again its record, lists and count are removed; `private/split/` and every leaf's directory are 0700 |
| `pico-lean/tests/leaf_children.rs`, `leaf_emulate.rs` | the real children on a fixture leaf: the leaf check passes at the heap it measured and ends with the heap model's exit at half of it; the leaf guest in the emulator commits the native record, fails against a changed one, and counts for the tier `PICO_GPU_MEM` names |
| `pico-lean/tests/orphans.rs` | the precheck child, told to hang, ends when the process that started it is killed (Linux, `test-faults`) |
| `pico-lean/tests/child_parent.rs`; `precheck::tests`: `a_child_tells_a_parent_that_is_gone_by_the_id_it_was_handed`, `a_child_is_handed_the_id_its_own_parent_has_for_it`, `the_end_of_a_child_without_its_parent_is_no_verdict_on_the_proof`; `splitprove::tests::the_worker_of_a_card_is_a_child_of_this_process`, `the_tier_of_the_cards_is_asked_of_a_child_of_this_process`, `the_tier_is_read_from_what_the_child_prints`, `the_tier_of_the_cards_is_asked_once_in_a_process`, `a_failed_worker_is_reported_with_the_cause_it_named` | a child tells that the process that started it is gone by the process id it was handed, not by process 1 being its parent, which it is whenever `pico-lean` is the entry point of a container. The real child goes on while its parent is the process that started it, ends at once with a status of its own when another process is, and goes on when it was handed no id (Linux); whoever waited for it reads that status as a failure of the tool, never as a refusal of the proof. The `prove-leaf` that a `cuda` build starts for each card is such a child: it is started with the id, ends at once when another process is its parent, and its status is read the same way; a `prove-leaf` run by hand reads no id. The child that learns the cards' memory tier (`__card-tier`) prints the tier of a build without cards (`PICO_GPU_MEM`, else 32) and ends at once without its parent. Under a lock of the output directory that the test holds alone, the real `prove-leaf` gets past the lock only as the worker of the process that holds it and said so: not when it was not told, not without a parent to take at its word, not when run by hand |
| `threads::tests` (three), `main::tests::a_command_that_can_reach_pico_builds_the_pool_for_its_work`, `pico-lean/tests/worker_stack.rs` | the workers of rayon's pool, and the threads this tool starts for Pico's work, have a stack of 16 MiB: a recursion of 4 MiB, twice what Rust gives a thread by itself, runs on each; `RUST_MIN_STACK` raises that stack when it names more (a worker of a pool built for 64 MiB holds a recursion of 24 MiB) and never lowers it (a smaller value, or one that is no number, is passed over); every command that can reach Pico's prover, key generation or emulator builds the pool, with `--threads` workers where given, and the children of the native checks build none; the real binary computes a program id with `RUST_MIN_STACK` set to 256 KiB, where a pool that took its stack from the environment aborted with a stack overflow |
| `rows::tests::chunks_as_the_sdk_does` | the counted run against the SDK's `execute_chunked`: the same committed bytes, cycles and chunk ends |
| `prove::tests`: `a_split_refuses_elf_before_any_work`, `the_plan_of_a_split_names_the_two_commands_that_go_on`, `a_stored_split_keeps_the_chunk_size_of_its_plan`, `a_refused_aggregate_changes_nothing_of_an_earlier_run`, `a_stored_split_is_opened_with_private_closed`, `a_split_that_commits_another_statement_writes_no_public_file`, `leaves_are_emulated_as_memory_allows` | what `prove`, `prove-leaf` and `aggregate` do around a split, each as its name says |
| `prove::tests`: `without_split_the_tool_chooses_for_the_default_checker`, `the_estimate_decides_at_either_end_and_the_count_in_between`, `the_choice_is_stated_with_its_case_and_its_figures`, `a_dry_run_says_its_rows_or_why_they_were_not_counted`; `onerun::tests`: `a_count_is_held_only_for_the_run_it_was_taken_on`, `the_kept_line_names_what_the_count_was_taken_on`; `rows::tests::the_count_stops_once_it_has_passed_its_limit` | the choice between one run and several parts: the three cases of the estimate of one run's global rows on both sides of each bound, the count where the estimate does not decide (always where a split is excluded), the line that states the choice, the count's record refused for another input, program, chunk size or memory tier, and a count that stops once it is over its limit |
| `splitprove::tests`: `a_named_leaf_must_exist`, `a_file_that_is_no_proof_is_not_counted_as_a_leaf_proof`, `uncounted_is_offered_only_to_a_leaf_without_a_count`, `a_stage_run_in_a_child_has_no_peak_memory` | a leaf number that does not exist is an error; the leaf proofs counted are those that verify; the advice after a refused count; `stages.tsv` |
| `splitprove::tests`: `the_aggregator_is_given_the_first_visible_card`, `the_aggregators_child_sees_one_card_and_is_told_how_to_prove`, `a_failed_aggregator_child_is_reported_with_the_error_it_left`; `advice::tests`: `an_error_handed_over_is_taken_over_whole`, `a_card_out_of_memory_is_told_from_other_failures` | the card the aggregator is proved on, by every form of `CUDA_VISIBLE_DEVICES`; what the child that proves it for a `prove` is given; its error is the error of that `prove`, with its kind, or the `prove` says that the child printed it; which failures on cards get which advice. That a process uses no other card is seen on cards alone (SV8, SV10) |
| `exclusive::tests` (five) | the lock of an output directory, alone and shared; the worker of a card works under the lock of the `prove` that started it and is refused under any other lock held alone; the lock of a leaf; a file written whole |
| `layout::tests`: `public_holds_exactly_what_the_run_wrote`, `what_was_put_into_public_during_a_run_is_not_in_the_result`, `a_link_put_in_the_place_of_public_is_not_followed`, `a_public_that_is_gone_at_the_end_is_made_anew`, `the_result_is_not_the_directory_the_run_started_on`, `what_is_written_into_public_after_the_move_is_refused`, `the_runs_own_files_must_still_be_what_it_wrote`, `a_planted_file_name_cannot_speak_inside_the_message`, `a_file_of_the_run_is_written_once` | a run's public files are written into a directory of its own and moved into place as `public/` at the end. A file put into `public/` meanwhile, under any name, the run's own included, is not in the result and is named in a warning; a link put in the place of `public/` is moved away and not followed; the result is another directory than the one the run started on, so nothing set on that one goes with it. What is written into `public/` after the move, or a link in its place, is refused by the last check |
| `plonk::tests`: `a_key_is_the_published_one_or_is_acknowledged`, `the_key_file_itself_is_held_to_the_published_one`, `the_document_publishes_the_key_the_verifier_is_held_to`, `the_published_key_is_for_the_pinned_whitelist` | the verifying key of `verify --plonk`: the published one, a test key, any other, one from the proof directory | the published key without a word; another refused with both hashes and both options, or accepted with a line that says so; `docs/wraps.md` publishes the value of the code, and the pinned Pico has the whitelist it is for |
| `kept::tests` (three); `prove::tests`: `a_kept_proof_is_released_only_as_a_proof_of_what_is_asked_now`, `a_kept_wrap_input_is_wrapped_by_the_next_run`, `a_failure_after_the_proof_says_where_the_proof_is_and_what_releases_it`, `a_split_that_commits_another_statement_writes_no_public_file` | a finished proof is kept under `private/release/`, whole or not at all, in a directory that is its owner's alone, and survives the start of the next run. With the proof of `examples/quick` that the repository ships as the kept proof: it is released, with the checks of a run of its own, when it is a proof of the statement and by the program asked for; it is removed and nothing is written when the statement differs, the program differs, a byte of it was changed, a wrap is asked for, or the save is not whole. A release that fails once the proof exists leaves it kept, says where it is and what releases it, and the next run releases it. With a stand-in gnark backend: a kept wrap input serves the other wrap, a gnark step that fails leaves it as it was, and the next run wraps it; a `--setup` whose gnark run fails before it wrote a key leaves no key directory, so the same command can be repeated (`plonk::tests::a_failed_setup_leaves_no_empty_key_directory`). A proof of another statement, made by this run, is not kept |
| `splitprove::tests::picos_refusals_name_the_leaf`, `real_leaf_proofs_pico_refuses_what_the_aggregator_does_not_claim` (ignored by default; needs a proved split) | Pico's SDK refuses a run whose sub-proofs are not the aggregator's claims before anything is proved, and this tool's message names the leaf, counted from 1. Nothing in this repository gives Pico's circuits a wrong leaf proof: the SDK refuses first, and what the circuits refuse is held by Pico's own tests |
| `verify::tests::a_proof_is_checked_only_under_an_id_the_verifier_gave`, `a_wrapped_proof_is_checked_under_each_id_given`, `a_wrapped_proof_of_another_program_of_this_build_is_named`; `main::tests::aggregate_offers_only_the_settings_it_uses`; `vkey::tests::only_the_single_run_guest_is_offered_elf` | `verify` with several `--vkey`; the flags of `aggregate`; `--elf` is named only for the single-run guest |

## Files named on the command line

The Challenge and the proof file are built and exported as the files the command names: Lake is
given each file's path, then asked which `.olean` it made of that file, and the answer has to be
in the place of the file's module in the project's own library directory. A `--public-module`
is built as a module. These
cases hold that against other targets of the same name in the Lake workspace. A case of the
first four that gives another statement or root than the project's own is a **blocker**: the
statement would come from another file than the one the command was given.

`run_named_files.sh` drives them (any `PL`; no proof is made; a few minutes, most of it the
first exports of the public environments). The projects are in `fixtures/lean/NamedFiles`:
`alone` (the Challenge `agreed : 1 + 1 = 2`, its proof and a module `Extra`); the same project
with a path dependency (`with-lib`, `with-exe`); the dependencies (`dep-lib`: libraries
`Challenge`, `MyProof` and `Extra`, each with `2 + 2 = 4` under the same theorem name, and a
module `DepOnly`; `dep-exe`: an executable `Challenge`); and `no-lib`, with files that are
modules of no library of the project, next to its dependency `dep-stray`, which has a module
named `Stray.lean`. Each case runs in a fresh copy of them, so nothing an earlier build left
decides it. The two cases with Lake's artifact cache keep that cache in the scratch directory
(`LAKE_CACHE_DIR`).

| ID | Case | Driven by | Expected |
|---|---|---|---|
| challenge-vs-lib | a dependency's library is named like the Challenge's module | `statement` in `with-lib` | the statement digest of `alone`, not the one `dep-lib` gives by itself |
| challenge-vs-exe | a dependency's executable is named like the Challenge's module | `statement` in `with-exe` | the statement digest of `alone` |
| proof-vs-lib | a dependency's library is named like the proof file's module | `prove --execute-only` in `with-lib` | ACCEPT, and the committed statement digest is that of `alone` |
| public-module-vs-lib | `--public-module Extra`, a module of the project, where a dependency's library is named `Extra` | `env-root` in `with-lib` | the root `alone` gives with the same flag |
| public-module-of-dep | `--public-module DepOnly`, a module that only the dependency has | `env-root --json` in `with-lib` | the module is among the environment's root modules |
| artifact-cache-cold | Lake's artifact cache is on (`LAKE_ARTIFACT_CACHE=true`) and empty | `statement` in `alone` | the statement digest of `alone` without the cache |
| artifact-cache-warm | the same project again from a clean build directory, the cache filled by the case before (an error if it holds no `.olean`) | `statement` in `alone`, after its `.lake` is removed | the same statement digest |
| challenge-in-no-library | the Challenge is a module of no library, and a dependency has a module named `Stray.lean` | `statement Stray.lean` in `no-lib` | refused (non-zero exit, no statement): "`Stray.lean` is a module of no library of this project" |
| nested-in-no-library | the same, in a directory | `statement Sub/Stray.lean` in `no-lib` | refused: "`Sub/Stray.lean` is a module of no library of this project" |
| challenge-as-another-module | the Challenge is in a library with a `srcDir`, so Lake builds it as `Moved`, not `src.Moved` | `statement src/Moved.lean` in `no-lib` | refused: "Lake does not build `src/Moved.lean` as the module `src.Moved` of this project" |
| proof-in-no-library | the proof file is a module of no library | `prove Stray.lean --execute-only` in `no-lib` | refused, with the `what to do:` line of this refusal |

## The proof of an earlier run

A `prove` or an `aggregate` on an output directory whose `public/` holds a finished proof does
not delete it. A list of checks comes first, before anything of the project is built, and a
run refused there changes nothing and says in its last line that the proof in `public/` is an
earlier run's. A run that goes on takes `public/` over: the proof is moved, with its files, to
a directory of its own under `private/earlier/` (`compress-<time>`, `groth16-<time>`,
`plonk-<time>`), one line says so, and a run that then fails before it writes `public/` says
it again after its error and leaves `public/` empty. No proof under `private/earlier/` is
replaced or removed. A finished proof is one `verify` can read, the files it reads for the
kind all there and none empty, with or without its `statement.json`: anything less is
removed, as a dry run's files are.

`run_earlier_proofs.sh` drives the CLI (any `PL` without `cuda`; no proof is made; about a
minute). Each case starts from an output directory into whose `public/` the shipped proof of
`examples/quick` was copied, and ends by verifying that proof where it then is. "Refused, not
changed" stands for: refused; the proof is in `public/` as before, nothing is under
`private/earlier/`, and the last line is `earlier proof: ... was not changed: it holds the
COMPRESS proof of an earlier run, not of this command`.

| Case | Second command on the directory | Expected |
|---|---|---|
| wrap-without-keys | `prove --groth16 --keys` with a directory that is not there | refused, not changed |
| plonk-without-srs | `prove --plonk --keys NEW --setup --srs` with a directory that is not there | the same |
| no-such-file | `prove` with a proof file that is not there | the same |
| split-with-skip-precheck | `prove --split always --skip-precheck`, which the flags rule out | the same |
| challenge-of-another-project | `prove --challenge` with the Challenge of another project | the same |
| elf-is-no-guest | `prove --elf` with a file that is no ELF | the same |
| elf-of-another-machine | `prove --elf` with the `pico-lean` binary itself, a program of the host | the same |
| export-is-no-export | `prove --export` with a file that is no Lean export | the same |
| out-in-lake-from-source | `prove --from-source quick --out .lake/build/proof`, the output directory in the build directory that Lake removes for the package named | the same |
| cache-not-trusted | `prove` with `PICO_LEAN_CACHE` set to a directory everyone can write | the same |
| docker-keys-with-a-colon | `prove --groth16 --keys DIR --setup` with `PICO_GNARK_IMAGE` set and a colon in `DIR` | refused, not changed, "Docker volume path contains a colon"; no container is started |
| foreign-file | `prove`, with a file of the user's beside the proof in `public/` | refused, not changed, "Nothing was changed": the proof and the file are in `public/` |
| public-leads-into-private | the proof moved to a directory under `private/earlier/` by hand and `public` made a link to that directory, then a dry run | refused, "leads into"; the link is left, and the proof verifies where it leads |
| other-theorem | `prove --theorem` with a name the Challenge does not have | refused after the export: `public/` is empty, the proof is in the one directory `private/earlier/compress-<time>` and verifies from there; the line `earlier proof: ...` when it is moved and again after the error |
| proof-does-not-compile | `prove` with a proof file Lean does not accept | the same |
| dry-run | `prove --execute-only` | succeeds: `public/` holds the dry run's two files, the proof is in the one directory `private/earlier/compress-<time>` and verifies from there; one line |
| dry-run-again | a second dry run | moves nothing and prints no such line; the proof is where the first put it |
| two-proofs-then-a-refusal | three commands on one directory: the first proof is moved by a second run; the proof of that run (the shipped proof of `sum-list-reverse`, put into `public/`) is there when a third run fails for a mistyped `--theorem` | `public/` is empty and both proofs are under `private/earlier/`, each in its own directory: the first verifies from the older one, the second from the newer one against its own Challenge; nothing was replaced |
| without-statement-json | the proof's `statement.json` removed from `public/`, then a dry run | the proof is moved all the same, with its three files, and verifies from its directory; one line |
| not-a-whole-proof | an empty `proof.bin` put beside a dry run's files in `public/`, after the proof was moved, then a dry run | the files are removed, no line is printed, and the proof under `private/earlier/` is as it was and verifies |
| aggregate-no-leaf-proof | `aggregate` over a stored split (from `prove --split always --execute-only`) none of whose leaves is proved | refused, "has no proof yet", not changed |
| aggregate-without-keys | `aggregate --groth16 --keys` with a directory that is not there | refused, not changed |
| aggregate-nothing-kept-serves | the same `aggregate`, with a file under `private/release/` that is no kept proof | refused, "has no proof yet", not changed; what is under `private/release/` is left |

The moves themselves are held by unit tests:

| Test | What it holds |
|---|---|
| `layout::tests`: `a_finished_proof_is_moved_to_a_directory_of_its_own_and_not_deleted`, `every_proof_moved_out_of_public_is_kept`, `a_time_stands_in_a_name_as_its_date_and_time_of_day`, `the_files_of_a_dry_run_are_removed`, `a_set_that_is_not_whole_is_removed_and_the_earlier_proofs_stay`, `a_proof_without_its_statement_json_is_whole_and_is_moved`, `a_foreign_file_refuses_the_run_before_anything_is_changed`, `a_failed_run_leaves_public_empty_and_the_earlier_proof_in_its_place`, `a_proof_that_cannot_be_moved_stays_in_public`, `a_public_that_leads_into_private_is_refused` | a proof of each kind is moved to a directory of its own with its files, named for its kind and the time, and the three lie side by side; a second and a third proof of a kind each get their own directory, also within one second, their names sort in the order of the moves, and what is already there is neither replaced nor removed; a dry run's files are removed; a set without one of the files `verify` reads for its kind, or with one of them empty, is removed, nothing is moved for it and the proofs under `private/earlier/` are untouched; a proof without its `statement.json`, or with an empty one, is moved with the files it has; a file that is not this tool's, and a link under one of its names, refuse the run with nothing changed; the files of two whole proofs, which no run leaves, each go to their own directory with the files of their kind; after a run that moved a proof and failed, `public/` is empty, the proof is in its directory, the error's last line names it, and the next run leaves it there; a proof that cannot be copied stays in `public/`; a `public` that is a link into the output's own `private/` refuses the run, and what it leads to is left |
| `prove::tests`: `a_refused_aggregate_changes_nothing_of_an_earlier_run`, `a_failed_run_says_where_the_earlier_proof_is`, `a_given_export_begins_as_a_lean_export_does`, `a_given_elf_is_one_pico_loads` | `aggregate` refused for its flags, a file in `public/` that is not a proof's, a stored split that cannot be read, or no stored split: `public/` is as it was, nothing is moved, and the last line says that the proof there is an earlier run's; the last line of a failed run before and after it takes `public/` over: none where the move itself fails, and the line of an untouched `public/` where the run fails before the move; `--export` is refused unless it begins as a Lean export does; `--elf` is refused unless Pico loads it (a text file, an ELF of another machine, one that is no executable). In a build without the leaf or the aggregator program, `prove --split always` is refused for that from its flags; in one without the aggregator program, `aggregate` is refused for it before it looks at the directory, with `public/` as it was (`a_split_refuses_elf_before_any_work` and the first of these, which hold in such builds as well) |

A wrap that takes the place of a default proof, and the aggregator's proof made again over a
released one, need a proof, and are held by the two slow tests. `run_groth16.sh` and
`run_plonk.sh` start their wrap on a `public/` that holds stale, empty proof files and require
that the wrap's three files are all it holds at the end, and that nothing of the stale ones is
kept under `private/earlier/`. For the proof in several parts they run `aggregate` twice more, without a
wrap and with it: each run moves the proof before it to a directory of its own, both then lie
under `private/earlier/` side by side, and each verifies from there. An `aggregate` that is refused,
for a file in `public/` that is not a proof's or (Groth16) for a key directory that is not
there, leaves the proof in `public/`.

## What an export reads

The statement and the root of the public environment are computed from the compiled modules
Lake itself uses for the Challenge and for what it imports, and from no other compiled file of
the workspace; a git dependency is its repository at the pinned commit. These cases hold that
against compiled files that a search by module name would find. A case that gives the values
of the planted file where `honest` is expected is a **blocker**: a verifier would accept a
proof of a statement that the sources it reads do not make.

`run_environment.sh` drives them (any `PL`; needs `lake`, `git`, `curl` and `tar`; one dry run,
no proof; about ten minutes). The packages are in `fixtures/lean/Environment`: `project` (its Challenge imports
`Lib.Defs` and states `one : secret = 1` and `two : secret = 2`), `library` (`Lib.Defs`, with
`def secret : Nat := 1`), `shadowing` (a package without that module), `shared-root` and
`modules`. The script compiles `Lib.Defs` once more with `secret := 2`, which is the file the
cases plant. `honest` is the root and the statement digest of `project` with `library` as its
sources have it, `planted` those of the other value. Git dependencies are local bare
repositories that the script makes. The cases share one cache of public environments, so a
case also fails if it is served an environment that was exported from other files.

| ID | Case | Expected |
|---|---|---|
| planted-required-first, planted-required-last | the planted `Lib/Defs.olean` is in the build directory of `shadowing`, which is required before `library`, and after it | `honest` |
| planted-dry-run | the same workspace, `prove --execute-only` of the proof of `one` | ACCEPT, and the committed statement digest is the honest one |
| planted-by-git | the planted file is tracked by the repository of the git dependency `shadowing` | refused: "the dependency `shadowing` carries compiled files in its repository" |
| leftover-of-an-import | `Lib.Defs` was a module of the project (the row `-before`: `planted`), then moved into `library`; the project's compiled file stays | `honest` |
| leftover-of-a-public-module | the same for `--public-module Lib.Defs` and a Challenge that imports nothing | the honest root |
| moved-from-a-dependency-first, -last | `Lib.Defs` was a module of the dependency `former`, then moved into `library`; `former` is required before `library`, and after it | `honest` |
| stray-module | the Challenge imports `Ghost`, of which there is only a compiled file in the build directory of `shadowing` | refused: "a module under the name `Ghost` is imported, and Lake names no compiled file for it" |
| toolchain-name-in-a-dependency | a directory `Std` in the library directory of `shadowing` | refused: "… under the root name `Std` of the toolchain's own library" |
| toolchain-name-in-the-project | a file `Init.olean` in the project's own library directory | refused, for `Init` |
| toolchain-module-altered | the whole of `Init` in the library directory of `shadowing`, with `Init.Data.Range.Basic` compiled from a source in which a range starts at 1 where none is given; Lake compiles `Ranged` (`def bound := [:3].start`) against it | refused, for `Init` |
| toolchain-module-removed | the entry removed and nothing else | `other`: Lake finds `Ranged` built and the altered value stays. This is what the refusal's advice is for, and what no later run can tell |
| toolchain-module-cleaned | then `lake clean`, as the refusal says | `honest` |
| toolchain-module-cached-cleaned | the same case with Lake's artifact cache on; the entry removed and `lake clean` | refused while the entry is there; then `other`: Lake takes the module back from its cache |
| toolchain-module-cache-cleaned | then `lake cache clean` and `lake clean`, as the refusal says for a cache that is on | `honest` |
| git-dependency, git-dependency-restored | `library` as a git dependency, as Lake fetched and built it; and again after the changes of the next three rows are undone | `honest` |
| git-dependency-edited, -edited-refresh | a source of the checkout is edited; with the stored environment, and with `--refresh-env` | refused: "the dependency `library` has local changes: `Lib/Defs.lean`" |
| git-dependency-untracked-file | a file in the checkout that the repository neither tracks nor ignores | refused the same way |
| hyphenated-name | a git dependency named `my-lib`: the manifest has `«my-lib»`, the checkout is `.lake/packages/my-lib` | `honest` |
| manifest-entry-not-loaded | the manifest has an entry for `shadowing`, which no lakefile requires any more; its checkout is there with a file edited, and then is not there | `honest` both times |
| entries-not-loaded | the manifest has entries for `shadowing` and `left-over`, which no lakefile requires any more; `library` builds in a directory of the project that its lakefile gives in full, and alone requires `inner` | `honest`: the question is asked again for the packages whose directories Lake's library directories begin with, and once more for `library`, which the project names |
| required-by-a-later-package | the project requires `first`, then `second`; `second` requires `third`, which requires `first`; `first` requires `library`. Lake loads all four, and its list of what the project depends on (`@:transDeps`) leaves `library` out | `honest`: each package of the manifest is asked for by its name |
| required-by-a-later-package-outside | the same with `buildDir = "../../outside"` in `library`; then a source of its checkout is edited | `honest`; then refused: "the dependency `library` has local changes" |
| packages-that-require-each-other | two `path` dependencies beside the project, each requiring the other | `honest` |
| dependency-requires-the-project | a git dependency `back` whose lakefile requires `project`, the project itself, by a path: Lake takes the project for it and loads nothing more; then with an entry named `project` added to the manifest | `honest` both times: the project is no package that the manifest has to list, and is not counted as one |
| dotted-package-names | beside `library`, a git dependency named `dotted.name` (the manifest has `«dotted.name»`) that requires one named `dotted.library`; neither holds a module | `honest`: Lake is asked for a package as the manifest spells its name |
| library-under-a-dotted-name | `library` itself is required under the name `dotted.library`, by `dotted.name` | `honest`: the statement is read from `.lake/packages/dotted.library`, the directory Lake names |
| name-listed-in-two-spellings | the workspace of dotted-package-names with one entry more in the manifest, `dotted.name`, beside `«dotted.name»`: Lake has no package under the first spelling, and names the package by the name of its directory, which both have | `honest`: the entry that is no package is asked for once and not again |
| slash-in-a-package-name | beside `library`, a git dependency named `with/slash` that requires nothing; its checkout is `.lake/packages/with/slash` | `honest`: the project names it |
| slash-named-package-requires-another | the package named `with/slash` requires `inner`, which nothing else requires | refused: "Lake cannot be asked what the package `with/slash` requires, for the `/` in its name: what only that package requires is not counted. Give the package a name without a `/`" |
| build-directory-outside | a git dependency whose lakefile has `buildDir = "../../outside"`, so that it builds in the project's `.lake` and not in its checkout; then a source of the checkout is edited | `honest`; then refused: "the dependency `library` has local changes": Lake has a package of its name, wherever it builds |
| colon-in-the-project-path | the project is under a directory `co:lon`; before and after a source of its git dependency is edited | refused both times: "the project's directory `…` has a `:` in it" |
| colon-in-a-package-name | a git dependency required as `co:lib`, whose checkout is `.lake/packages/co:lib`; before and after an edit | refused both times: "the name of the package `co:lib` has a `:` in it" |
| lake-directory-a-link | the project's `.lake` is moved to another directory and a link is in its place | `honest` before and after |
| path-dependency-copied | `library` is a `path` dependency with `copy = true`, which Lake builds in its copy under `.lake/packages` | `honest` |
| manifest-out-of-date-before, manifest-out-of-date-url | the manifest pins `library` to a repository with the other value, and the lakefile names that repository too; then the lakefile names the repository of the sources, and the manifest stays | `planted`; then refused: "the lakefile and `lake-manifest.json` name different sources for the dependency `library` (another git url and git revision)" |
| manifest-out-of-date-commands, -from-source | that workspace: `env-root`, `statement`, `prove` and `verify`; and with `--from-source library` | each refused the same way, with exit 1 |
| manifest-out-of-date-stored | in a project whose root and statement have been computed twice, the second time from the stored environment, the manifest alone is replaced by one that pins the other repository; then `env-root`, `statement`, `prove` and `verify`, none with `--refresh-env` | `honest` both times, with one export; then each refused, with exit 1: every command has Lake load the workspace before it looks for a stored environment |
| manifest-out-of-date-rev, -updated | the lakefile names a newer revision of `library`, with the other value, and the manifest stays; then `lake update library` | `honest` before; refused; then `planted`, the value of the new revision |
| manifest-another-commit | the lakefile requires `library` at a commit; in the manifest the commit that is built (`rev`) is changed to a newer one, with the other value, and the revision that was asked for (`inputRev`) is left | `honest` before; then refused: "`lake-manifest.json` pins the dependency `library` to the commit `…`, and has `…` as the revision that was asked for" |
| manifest-out-of-date-lean | the same with a lakefile written in Lean | `honest` before; then refused |
| package-override | `.lake/package-overrides.json` replaces `library` by a directory with the other value | `honest` before; then refused: "the package `library` is not the one `lake-manifest.json` pins" |
| artifact-cache-on | the git-dependency project with `LAKE_ARTIFACT_CACHE=true` and a cache directory of the case | `honest` |
| challenge-edited | `env-root` and `statement`, a theorem added to the Challenge, both again, in a cache of the case's own | `honest` both times; the environment is exported once, and not again after the edit |
| second-challenge-same-imports | then `env-root` of `Second.lean`, another Challenge with the same imports | `honest`, served from the cache |
| forged-in-place | in the checkout's build directory, which the repository ignores, the compiled `Lib.Defs` is replaced by the planted one, and its hash and Lake's record of the build are changed to match | `planted`: Lake takes the file for up to date, and nothing in the workspace tells it from what the source compiles to. The environment is the one of the files as they are, not the one stored before |
| forged-from-source | the same workspace with `--from-source library` | `honest` |
| forged-by-git, forged-by-git-from-source | the same forged build directory, tracked by the dependency's repository; without and with `--from-source` | refused: "… carries compiled files in its repository" |
| module-archive-by-git, -again | the dependency builds into `out`; its repository tracks `out/ir/Lib/Defs.ltar`, the archive of the module compiled with the other value, and the record (`.trace`) of the sources' build, and ignores what Lake unpacks; run twice | refused both times: "… carries compiled files in its repository" |
| module-archive-by-two-repositories | the archive over two repositories: `library` keeps its library directory in the checkout of `carrier` (`leanLibDir = "../../carrier/store"`) and tracks `out/ir/Lib/Defs.ltar` of the other value; `carrier` tracks the record of the sources' build and ignores what Lake unpacks | refused: "the dependency `library` carries compiled files in its repository" |
| prebuilt-archive | the dependency's lakefile sets `preferReleaseBuild` and names a release that holds the forged output; fresh workspace | `honest`: the tool does not let Lake fetch the archive, and the package is compiled from its sources |
| prebuilt-archive-empty-variable | the same with `LAKE_NO_CACHE=` in the environment, a variable without a value | `honest`: to Lake such a variable is not set, and the tool sets it |
| prebuilt-archive-fetched | the same with `LAKE_NO_CACHE=false` in the environment | `planted`: Lake downloads and unpacks the archive by itself, and nothing tells it from what the source compiles to |
| prebuilt-archive-from-source | that workspace with `--from-source library`, the variable still `false` | `honest` |
| mistake-in-the-own-file | the Challenge has a theorem Lean does not accept | refused: "`lake build ./Challenge.lean` failed", without the line about prebuilt builds: Lake names the Challenge alone as what failed |
| not-compilable | `Lib.Defs` of the dependency runs a tool when it is compiled, and the tool is not there; the dependency has a release with its build | refused: the build fails, and after the error comes the line "note: for the case that what failed to compile is a package the project depends on …" |
| not-compilable-prove | the same workspace, `prove --execute-only` | the same line on the terminal; what Lake said of the build is in the private log only |
| not-compilable-built-outside | then `lake clean library` and `lake build ./Challenge.lean` outside the tool, where Lake fetches the release | `honest` |
| release-archive | the dependency's library needs the package's release (`needs = [":release"]`), which holds the forged output | `planted`: Lake fetches and unpacks it; nothing tells it from what the source compiles to |
| release-archive-from-source, release-archive-kept-from-source | the same with `--from-source library`, in a fresh workspace and in the one that has the archive already | refused: "--from-source: Lake was about to unpack a prebuilt archive" |
| from-source | `--from-source library` on the honest project | `honest` before and with it, and the compiled module is newer than the first run's |
| from-source-the-project | `--from-source project`, the project's own package | `honest` |
| from-source-no-such-package | `--from-source` with a name that is no package | refused: "--from-source: `lake clean …` failed" |
| from-source-lakefile | a dependency whose lakefile is written in Lean, which Lake keeps compiled under `.lake/config`; `--from-source library` | `honest`, and the compiled lakefile is written again |
| compiled-in-the-projects-repository | the project is a git repository that tracks its own `Challenge.olean` | `honest` before; then refused: "the project carries compiled files in its repository" |
| sysroot-variable | `LEAN_SYSROOT` names a directory that is no toolchain | `honest` |
| killed-run-directory | a directory `modules-left` in the cache, as a killed run leaves one | `honest`; the directory is removed, and the run leaves none of its own |
| shared-root-name | the project has `Lib.Local`, the dependency `Lib.Defs`, and the Challenge imports both | the root and the statement of the same project with the module under a root name of its own |
| module-system-challenge | a Challenge with a `module` header, which imports a module that imports another privately | the root and the statement of the same Challenge as a plain file |
| module-system-public-module | `--public-module Mid`, a module of the module system, for a Challenge that imports nothing | the root of the Challenge that imports `Mid` |

Rows that expect `planted` or `other` show what is not closed, or the state a case starts from:
the `-before` rows, `forged-in-place`, `prebuilt-archive-fetched` and `release-archive` (what
Lake itself takes, which `--from-source` is for), `toolchain-module-removed` and
`toolchain-module-cached-cleaned` (what the advice of the refusal is for). Lake writes the
manifest in the reverse order of the requirements, so the package that is required last is
searched first: of the paired rows, `planted-required-last` and `moved-from-a-dependency-last`
are the ones an exporter that searches by name fails, and their `-first` twins give `honest`
on any exporter. `artifact-cache-on` and `git-dependency` hold what honest projects already
had.

`lean::tests` holds the parts: Lake's answers (`lake_answers_a_query_with_a_path_and_a_setup_for_each_target`,
`what_is_read_is_what_the_setups_list`, `what_a_module_of_the_module_system_reads_is_what_its_importer_is_given`,
`a_module_has_one_set_of_files`,
`the_files_own_module_is_apart_unless_a_module_beside_it_reads_it`), the directory of links
(`a_module_directory_shows_the_named_files_and_nothing_else`,
`a_directory_is_shown_whole_only_where_it_holds_nothing_else_that_is_compiled`,
`a_root_name_of_two_packages_is_shown_file_by_file`,
`a_module_directory_among_others_is_removed_when_no_run_holds_it`), the toolchain's names
(`root_names_of_a_library`, `a_module_of_the_workspace_under_a_toolchain_name_is_refused`), the
packages of the workspace (`manifest_packages`, `a_repository_with_compiled_files_is_refused`,
`a_compiled_file_is_one_wherever_the_repository_has_it`, `a_checkout_with_local_changes_is_refused`,
`a_file_taken_out_of_the_index_under_lakes_directory_is_a_change`,
`a_replacement_ref_does_not_hide_a_change`,
`git_is_asked_whatever_the_environment_says`, `the_changes_git_lists`,
`a_git_dependency_is_held_to_a_repository_of_its_own`,
`a_package_that_lake_does_not_load_is_not_asked_about`,
`lake_answers_with_what_each_package_requires`,
`a_package_lake_loads_is_held_to_its_repository_wherever_it_builds`,
`a_colon_in_what_lake_joins_into_its_list_is_refused`,
`a_library_is_of_a_package_by_the_path_lake_prints`,
`a_package_whose_build_directory_is_a_link_is_in_its_place`,
`an_override_of_the_manifest_is_refused`,
`a_manifest_that_lake_calls_out_of_date_is_refused`,
`an_entry_pins_the_commit_that_was_asked_for`,
`compiled_files_in_the_projects_own_repository_are_refused`), Lake's own Lean
(`lake_is_not_told_of_another_lean`), prebuilt builds
(`a_variable_without_a_word_lake_reads_is_not_the_users_choice`,
`the_line_on_prebuilt_builds_is_not_for_a_failure_in_the_file_itself`), and `--from-source`
(`from_source_takes_package_names_and_has_lake_compile_locally`,
`a_tar_that_does_not_run_as_it_has_to_is_no_tar_of_a_run`,
`the_calls_of_the_tar_of_a_run_are_on_record`); `public::tests` the cache key
(`files_digest_is_of_the_names_and_the_content`).

## Leak checks

| ID | Check | Expected |
|---|---|---|
| X1 | stdout + stderr of every `prove` (all cases), after removing the text of the runner's own `--fault` arguments (which name private declarations on purpose) | no private name (`helper`, `sumList_append`, `small_fact`, `_private`, `Tok`, `evil…`) |
| X2 | `out/public/` of S-P1 | exactly `proof.bin bundle.bin committed.bin statement.json`; no private name inside |
| X3 | committed bytes | decode to the 7 `PublicStatement` fields, no trailing bytes, so no salt (unit test `public_statement_round_trips_and_rejects_trailing_bytes`, not the runner) |

## Not covered yet

- A real-dependency tier (a Mathlib-sized public environment): none remains since the EthLib
  Smart/MOV sample was removed. `examples/ethlib-nonce-reuse` is that kind of example; its README
  says how it is run by hand.
- R5 (public theorem proved with `sorry` in a lake dependency): fixture T3 pending the
  "Pub = core + lake dependencies" path being runnable.
- Stack overflow beyond `deep200k` (only if the guest does not already stop it), N19c evil guest.
