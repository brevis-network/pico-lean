import Lake
open Lake DSL

package «EllipticLogarithmSearch»

-- The development at the commit the example was measured against (Lean v4.36.0, Mathlib v4.36.0):
-- brevis-network's fork of LucBefpon/elliptic-logarithms-lean, branch build/lakefile.
require «ellipticlogarithms» from git
  "https://github.com/brevis-network/elliptic-logarithms-lean" @ "4f2c31a6caff4e01aa1ec20039cde663f291e6ee"

@[default_target]
lean_lib «EllipticLogarithmSearch» where
  globs := #[.submodules `EllipticLogarithmSearch]
