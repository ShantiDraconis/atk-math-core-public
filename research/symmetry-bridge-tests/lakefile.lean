import Lake
open Lake DSL

package symmetryBridgeTests where

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.19.0"

lean_lib SymmetryBridgeTests where
  roots := #[`SymmetryBridgeTests]
