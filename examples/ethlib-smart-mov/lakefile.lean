import Lake
open Lake DSL

package «SmartMov»

-- EthLib at the commit the sample was measured against (Lean v4.36.0, Mathlib v4.36.0).
require «EthLib» from git "https://github.com/ethereum/EthLib" @ "1f08cb217ad7ba56624baffa4f8f9ecbdf923825"

@[default_target]
lean_lib «SmartMov» where
  globs := #[.submodules `SmartMov]
