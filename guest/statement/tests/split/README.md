# Fixtures for the tests of split proofs

Each `.ndjson` here is the export of the `.lean` file of the same name, written by Lean
v4.36.0's `leanexport`. The Lean files use nothing of Lean's own library in their terms, so an
export holds the declarations of the file and no others. The namespace `Lib` stands for the
public environment, the namespace `Priv` for the prover's private proof.

| File | Exported names | What it is for |
|---|---|---|
| `Chain` | `Priv.target` | an honest proof with every kind of unit: definitions, theorems, a structure with projections, a container with a type nested in it, a mutual block, an opaque constant, a definition with an abstracted proof |
| `Unfold` | `Priv.target` | a proof that checks only if the proof of the private theorem `reach_zero` is unfolded |
| `UnfoldDef` | `Priv.target` | the proof of `Unfold` with `reach_zero` stated as a definition, whose value later proofs may unfold |
| `Forged` | `Priv.target Priv.harmless` | the declarations of `Unfold` with another proof body for `reach_zero`, which a theorem's digest does not cover, and a proof of the false `Same one two` that checks only if that body is unfolded |
| `W` | `Priv.w` | a true statement whose proof the checker accepts only while `reach_zero` is an axiom |
| `WDefs` | `Priv.t` | `W` with `reach_zero` a definition in two steps (`reach_in`), and a target that uses `w`: refused while both values are in reach, accepted by a leaf whose export leaves out the record of `reach_in` |

`Forged`, `W` and `WDefs` hold declarations Lean's kernel would refuse or was not asked about
(`debug.skipKernelTC`); they are inputs for the guest's checks, not Lean proofs.

To write them again, with the toolchain's `lean` and `leanexport` on `PATH`:

```sh
for m in Chain Unfold UnfoldDef Forged W WDefs; do lean -o $m.olean $m.lean; done
LEAN_PATH=. leanexport Chain -- Priv.target > Chain.ndjson
LEAN_PATH=. leanexport Unfold -- Priv.target > Unfold.ndjson
LEAN_PATH=. leanexport UnfoldDef -- Priv.target > UnfoldDef.ndjson
LEAN_PATH=. leanexport Forged -- Priv.target Priv.harmless > Forged.ndjson
LEAN_PATH=. leanexport W -- Priv.w > W.ndjson
LEAN_PATH=. leanexport WDefs -- Priv.t > WDefs.ndjson
```
