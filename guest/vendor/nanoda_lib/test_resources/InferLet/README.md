# Fixture for the typing of `let`

`export` is the export of `InferLet.lean`, written by Lean v4.36.0's `leanexport`: one
declaration per shape of `let` the kernel's `infer_let` has to type (a dead `let`, a `let` the
body's type depends on, nested lets, a `let` in a binder's type, a let-local under the `Nat`
literal extension, a value that is a β-redex projected out of, a body whose typing reduces the
let-local itself, a value that is a `let`, a body that does not use the variable). `src/tests/infer_let.rs` checks
every declaration and looks at the shape of the inferred types.

To write it again, with the toolchain's `lean` and `leanexport` on `PATH`:

```sh
lean -o InferLet.olean InferLet.lean
LEAN_PATH=. leanexport InferLet -- Priv.deadLet Priv.keptLet Priv.letBetaDead Priv.letBetaKept \
  Priv.lamBeta Priv.lamBetaKept Priv.nested Priv.nestedKept Priv.letInPi Priv.letInLam \
  Priv.letInBinderReduces Priv.natLet Priv.natLetVar Priv.projRedex Priv.projRedexReduces \
  Priv.projLet Priv.letTypeWhnf Priv.letTypeWhnfReduces Priv.natLetWhnf Priv.natLetWhnfReduces \
  Priv.letOfLet Priv.letOfLetReduces Priv.letUnused Priv.letUnusedReduces > export
```
