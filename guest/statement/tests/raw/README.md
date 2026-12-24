# Exports for the tests of the leaf guest's check

These exports are written by hand and no Lean source stands behind them: each holds something
Lean refuses. All of them start with the types `P.False`, `P.True` and `P.N`, the last with two
constructors, and none uses anything of Lean's library. `tests/raw_checks.rs` runs them.

| File | What it holds |
|---|---|
| `PropStruct` | a structure `P.S` with a field of type `P.N`, whose sort `P.foo` is a definition equal to `Prop`, and `P.out`, the projection of that field: data taken out of a proof |
| `Negative` | an inductive type `P.Bad` whose constructor takes a function from `P.Bad`, written with the definition `P.Neg2`, which unfolds to `P.Neg`, which unfolds to the function type |
| `LargeElim` | an inductive proposition `P.W` whose recursor eliminates into every sort, although its constructor has a field of type `P.Q`, which is `P.N`: data. The sort of `P.Q` is the definition `P.TT` |
| `Circular1` | `P.t2 : P.False` with a body that does not prove it, and `P.t1 : P.False` proved by `P.t2` |
| `Circular2` | the same with `P.t1` and `P.t2` exchanged |
