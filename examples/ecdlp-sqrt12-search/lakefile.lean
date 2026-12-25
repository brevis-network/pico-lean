import Lake
open Lake DSL

package «EcdlpSqrt12Search»

-- The development (Lean v4.36.0, Mathlib fc4f59e): the `lean/ec-dlog-sqrt12` tree of
-- brevis-network's fork of kzoacn/math, whose lakefile builds the modules the main theorem
-- imports from the fork's four source trees.
require «sqrt12» from git
  "https://github.com/brevis-network/math" @ "30646b1695ea31e5bffc44a536a6e082d227e490" / "lean/ec-dlog-sqrt12"

@[default_target]
lean_lib «EcdlpSqrt12Search» where
  globs := #[.submodules `EcdlpSqrt12Search]
