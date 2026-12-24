# pico-lean test matrix

Every case names its input, how it is driven, the layer that must reject it and why. A case passes
when the named layer rejects it; a negative case accepted anywhere is a **blocker**. `run_matrix.sh`
implements this table (case IDs match).

## Layers

| Code | Layer | Trusted? |
|---|---|---|
| L0 | prover side: `lake build` / `leanexport` | no |
| L1 | `pico-lean prove` native precheck | no |
| L2 | guest: parse, Merkle / non-membership, kernel check, policy; panics, commits nothing | **yes** |
| L3 | Pico verify inside `pico-lean verify`: bundle decode, `verify_compress`, committed-bytes binding (exit 4); with `--groth16`, gnark checks `proof.data` against the verifier's `--groth16-vk` with `--vkey` and the committed bytes as public inputs (all exit 4, so a wrong `--vkey` is exit 4 there, not V3, except the id of the other `--checker`'s guest, which is named and is exit 3; `tests/run_groth16.sh`) | **yes** |
| L4 | `pico-lean` statement compare: committed bytes == `PublicStatement::expected(...)` from the verifier's own Challenge + public env (`verify` exit 5; with `--execute-only` the runner compares `decode` with `statement`) | **yes** |
| V3 | `pico-lean verify` vkey pin: bundle `vm_vk` == `--vkey` (exit 3) | **yes** |

L0/L1 only save time; the prover controls them. So every case they catch through the CLI ("Nxx") is
re-run with them bypassed ("Bxx": `prove --export X --skip-precheck --execute-only [--fault ...]`, the
`test-faults` build) and must still be rejected by L2 or L4.

Tiers: **fast** = precheck + guest execute, no proof. **slow** = full COMPRESS prove + verify ("S-", "N17"–"N24").

Fixtures: Lean sources in `fixtures/lean/{T1,T2,T2dup}` and `fixtures/comparator/*`; exports by
`scripts/gen_exports.sh`, hand-corrupted exports (`M-*`) by `scripts/gen_mutations.sh` (generated on the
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
| P5 | EthLib sample | see section E | cli, fast + slow | ACCEPT |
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

Bundle offsets: bundle = magic(8) ‖ version(4) ‖ zstd(bincode fixint `MleVkBundleV3`); body = vm_vk
`Vec<u32>` (8-byte len + 20×4) at 0, `vk_root` at 88, members len at 120, first member's first sibling at 204.

## E. Real-dependency tier: EthLib Smart/MOV sample

`secp256k1_resists_smart_and_mov : Nat.card curve.Point ≠ Fp.modulus ∧ ∀ j < 100, p^(j+1) % #E ≠ 1` over
Mathlib's `WeierstrassCurve.Affine (ZMod p)`; the proof uses EthLib's public `card_point` plus two private
helpers (`decide`, `decide +kernel`). Public env = core + Mathlib + EthLib + lake deps (~1,658 public units in
the pruned closure, 4 private; full closure 26,555 decls). The test sources are not committed (they need a
Mathlib-sized build); `examples/ethlib-smart-mov` holds the honest proof. Runner: `ETH_PROJ=<built copy of
examples/ethlib-smart-mov>`, with the negative sources added next to `SmartMov/MyProof.lean`; a case whose file
is missing is reported SKIP.

| ID | Input | Expected (cli first / trusted) | Note |
|---|---|---|---|
| E1 | MyProof.lean | ACCEPT (fast + slow) | measures real-dependency cost |
| E2 | NegWrongStmt.lean (same name, only the first conjunct) | L1 / **L4** | bare nanoda accepts it (27,052 decls) |
| E3 | NegSorryHelper.lean | L1 / **L2** | `sorryAx` |
| E4 | NegAxiom.lean | L1 / **L2** | private axiom |
| E5 | NegNativeDecide.lean | L1 / **L2** | `…native_decide.ax_1_1` |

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

`run_features.sh` covers the other direction, proofs Lean accepts. It dry-runs the twenty theorems
of `fixtures/lean/Features`, each written to exercise one feature of a kernel checker, with each
checker, and compares the verdicts and the reasons for the refusals with the table in the script:
the default guest accepts 18 and the second guest 17 (it also refuses a proof that needs the proof
of a private theorem unfolded).

`guest/conron/tests` holds the second checker's own tests: con-ron on the inductive blocks of
`guest/statement/tests/upstream` that Lean's kernel refuses, runs with a public environment, and
the corpus tests over a directory of exports.

## Split proofs (native)

A proof too large for one run of the guest is checked as several leaves and one aggregator
(`prove --split`). These cases check a split natively: every leaf's check and the aggregator's
function run as host code, the same code the leaf and aggregator guests run. No proof is made
in them, so "L1" here is the leaf precheck and the native aggregator walk; the leaf guests run in the
emulator only.

`run_split.sh` drives the CLI (`PL` built with `test-faults`):

| ID | Case | Input | Expected |
|---|---|---|---|
| SP1 | `--split always` on a proof that fits one leaf | examples/quick | 1 leaf; committed statement == `statement` |
| SP2 | a cap on cycles below one declaration (`--split-cycles 1000000`) | examples/quick | 2 leaves, each one declaration over the cap alone; same statement |
| SP3 | a small cap (`--split-cycles 20000000`) | examples/sum-list-reverse | 2 or more leaves; same statement |
| SP4 | every two-leaf cut, and one unit a leaf (`--fault split-at:<positions>`) | examples/sum-list-reverse | every cut accepted with the same statement |
| SP5 | the same split twice | examples/sum-list-reverse | same `committed.bin`, another leaf record (fresh salt per leaf) |
| SP6 | a leaf's witness changed after the host built it (`--fault leaf-witness-flip:0`) | examples/sum-list-reverse | **the leaf's check** refuses it (the error is in that leaf's `precheck.log`); no `committed.bin` |
| SP8 | private names on the terminal in every run of this table | — | none |
| SP9 | a proof that needs the proof of an earlier private theorem unfolded, in one run (`--split never`) and in several parts (`--split always`) | `guest/statement/tests/split/Unfold.lean` as a project | one run accepts it with the expected statement (the single run does not seal); in several parts exit 1 from the native check: the terminal says why and what to do (state that theorem as a definition; the linter option), and names no declaration; `private/refused-declaration.log` names the proof that failed |
| SP10 | the same proof with that theorem stated as a definition, one unit a leaf | `split/UnfoldDef.lean` as a project | accepted, same statement |
| SP12 | the leaf guests of SP3 in the emulator | examples/sum-list-reverse | every leaf's guest ran, committed the record of its native check, and left its exact count of global rows in its directory (`emulated.txt`, with the chunk size and the digest of its input) and in `plan.json` |
| SP11 | every leaf given everything its units reach (`--fault split-whole-reach:`), against leaves given only what their checks look up (SP4) | examples/sum-list-reverse | same statement; the reduced leaves load fewer public declarations; the run's summary counts 6 of 6 inputs reduced and 0 refused when reduced (0 of 6 reduced under the fault) |
| SP13 | the stored split of SP2 through the leaf guest in the emulator (`prove-leaf --execute-only`) | examples/quick | every leaf commits the record of its native check |
| SP14 | `aggregate` on a split whose leaves have no proof; `prove-leaf --leaf 3` on two leaves | examples/quick | refused at once: "leaf 1 of 2 has no proof yet", with the command that proves it; "there is no leaf 3"; no `proof.bin` |
| SP15 | a stored leaf record changed by one bit, then `prove-leaf` | examples/quick | refused when the split is read back |
| SP16 | a stored leaf whose count of global rows was deleted, then `prove-leaf` | examples/quick | refused before any keygen: the leaf has no count; `--execute-only` counts it again |

## Split proofs (proved)

`run_split_prove.sh` makes real proofs of examples/quick in two leaves (`PL` built with
`test-faults`, without `cuda`; about an hour on a 64-thread CPU host). Each wrong leaf proof is
given to `aggregate` twice: with pico-lean's own comparison of the aggregator's claims with the
leaf proofs, and with it off (`--fault split-unchecked:own`), where the proof system has to refuse.

| ID | Case | Expected |
|---|---|---|
| SV1 | `prove --split always --split-cycles 1000000` | proved in 2 leaf proofs and an aggregator proof; `verify` with the aggregator's id accepts |
| SV2 | `verify` of that proof with the single-run guest's id, with the leaf's id, with the single-run and the aggregator's ids together | exit 3, exit 3, exit 0 |
| SV3 | `prove-leaf` on the finished run | both leaf proofs found and verified, nothing proved |
| SV4 | the unsplit proof of the same theorem (`--split never`) | the same `committed.bin` but for `checker_id`; `verify` with the aggregator's id exits 3 |
| SX1 | the split proof's files, and the unsplit proof's, laid out as a chain of one segment (`public/segments/0000/`) | refused: under the proof's own id exit 5, "committed bytes"; under the other id exit 3 |
| SX2 | a chained proof (sum-list-reverse without `--split`, `--segment-chunks 9`: 2 segments); one segment's files in the place of a proof in one piece | the chain verifies under the single-run id (exit 0), not the aggregator's (exit 3); the segment alone exits 5 |
| SR1 | leaf 1's proof replaced by a proof of another program that committed leaf 1's record (needs `OTHER_PROGRAM`) | refused at once, "leaf 1 of 2 … a proof of another program" |
| SR2 | leaf 1's proof replaced by leaf 1's proof of a second run of the same split (other salts) | refused at once, "leaf 1 of 2 … committed another record" |
| SR3 | the two leaf proofs exchanged | refused at once, "leaf 1 of 2 … is the proof of leaf 2" |
| SR4 | leaf 2's proof left out | refused at once, "claims 2 leaf proof(s) and 1 are given" |
| SR5 | leaf 1's proof replaced by leaf 1's proof under another public environment (`--public-module`) | refused at once, "leaf 1 of 2 … committed another record" |
| SR1:proved to SR5:proved | the same five with `--fault split-unchecked:own` | the aggregator's tree is proved and **its root does not verify** ("stopped at [root verify]"); no proof is written |
| SR6:seam, SR6:tree | exchanged leaf proofs, the aggregator's own leaves given the digest the guest committed (`split-chain:guest`); then with Pico's host-side checks off too (`split-unchecked:pico`) | Pico's check of the seam refuses before the tree; without it the tree or its root does |
| SC | `aggregate` with no fault on the same directory | proved; `verify` accepts |
| SV5 | a second run by its three commands: `prove --split … --execute-only`, `prove-leaf` (leaf 1 found, leaf 2 proved), `aggregate` | `verify` accepts; same `committed.bin` as SV1 |

The rules themselves are tested in `cargo test -p pico-lean`, through the same host path with the
leaf check run in-process (`split::tests`, which needs no Lean toolchain except where noted):

| Test | What it holds |
|---|---|
| `every_cut_of_the_tracked_fixtures_gives_the_split_statement` | every two-leaf cut, one unit a leaf, and a new leaf at every second and every third unit, of `guest/statement/tests/split/Chain`, of `split/W` (accepted because a checked theorem is an axiom from then on) and of the two accepted `upstream/staged_*` exports |
| `every_cut_of_the_examples_and_test_projects_gives_the_split_statement` | the same for both small examples, T1 (three variants), T2 and T2dup, from the exports `scripts/gen_exports.sh` writes (`PICO_LEAN_EXPORTS`; skipped when unset) |
| `a_proof_that_unfolds_an_earlier_private_theorem_is_refused_in_every_cut` | `split/Unfold`: accepted by the single check and refused by every two-leaf cut, with the failing declaration's name in the private part only; `passes_without_sealing` says the advice applies |
| `leaves_given_only_what_their_checks_look_up_give_the_split_statement` | every cut again with each leaf reduced to the declarations the profile saw its checks look up (and what the target's statement reaches): same statement, no reduced leaf refused, shorter assumed lists. And every such leaf followed with the checker's recorder: its check of each declaration returns as the unsplit check's does, having looked up the same declarations (the leaves of a cut, in order, give the unsplit run's list of declarations and lookups) |
| `a_reduced_leaf_refuses_the_declaration_a_sealed_run_refuses` | `split/Unfold`, which a check that seals refuses at one declaration (the single run does not seal, and accepts it): a reduced leaf that ends with it accepts the declarations before it with the same lookups as the whole run and refuses the same declaration, having looked up the same ones |
| `a_leaf_that_lacks_a_declaration_it_needs_is_refused_and_then_given_its_whole_reach` | a table damaged so that a leaf's reduced input lacks what it needs: the leaf is refused by its own check, run again with its whole reach, counted (`refused_when_reduced`, `plan.json`) and reported with a warning; the undamaged run reports 0 |
| `a_tampered_leaf_input_is_refused_by_the_leaf_check` | a flipped Merkle sibling, a trailing byte, a missing witness entry: refused by `check_leaf`, with the host sending the input unexamined |
| `a_declaration_passed_off_as_assumed_is_refused_by_the_aggregator` | a leaf told that a declaration it should check is assumed passes its own check and is refused by `aggregate` |
| `the_aggregator_and_the_claims_refuse_lists_and_orders_no_leaf_run_gave` | a shortened list, swapped leaves, a dropped target leaf, another salt |
| `a_leaf_over_the_heap_is_cut_again_and_a_declaration_over_it_alone_is_refused`, `a_leaf_measured_over_the_row_limit_is_cut_again` | the re-cut after a leaf precheck, and the refusal when one declaration alone is over a limit |
| `cutter::tests` | the cutting rule on hand-made tables: a leaf filled to the row limit less the margin, the heap budget and the optional cap on cycles, the cost of loaded interfaces, shared terms, a reference priced at the width of the leaf's own tables, refusals by name, and that every unit is in exactly one leaf |
| `cutter::tests::the_fitted_model_predicts_measured_guest_runs`, `prove::tests::estimate_matches_measured_guest_runs` | the cycle model against 24 guest runs measured in the emulator (1.4 M to 280 G cycles): from 10% fewer to 13% more cycles than predicted above five million cycles; and against five runs of arithmetic on large numerals, where it is known to be off by up to a factor of two |
| `the_emulators_count_decides_a_cut_and_a_refusal`, `a_leaf_whose_guest_disagrees_with_its_native_check_ends_the_run` | with a counter in place of the emulator: a leaf over the row limit by its count is cut until every leaf is within it, the counter is given each leaf's native record, one declaration alone over the limit is refused by name on the count, and a guest that does not commit the native record ends the run |
| `leaf::tests::a_stored_count_admits_its_own_input_at_its_chunk_size_within_the_limit` | the count kept in a leaf's directory admits the leaf for proving only for the input it was taken on, at the chunk size it was taken at, and within the limit |

## Leak checks

| ID | Check | Expected |
|---|---|---|
| X1 | stdout + stderr of every `prove` (all cases), after removing the text of the runner's own `--fault` arguments (which name private declarations on purpose) | no private name (`helper`, `sumList_append`, `small_fact`, `_private`, `Tok`, `evil…`) |
| X2 | `out/public/` of S-P1 | exactly `proof.bin bundle.bin committed.bin statement.json`; no private name inside |
| X3 | committed bytes | decode to the 7 `PublicStatement` fields, no trailing bytes, so no salt (unit test `public_statement_round_trips_and_rejects_trailing_bytes`, not the runner) |

## Not covered yet

- R5 (public theorem proved with `sorry` in a lake dependency): fixture T3 pending the
  "Pub = core + lake dependencies" path being runnable.
- Stack overflow beyond `deep200k` (only if the guest does not already stop it), N19c evil guest.
