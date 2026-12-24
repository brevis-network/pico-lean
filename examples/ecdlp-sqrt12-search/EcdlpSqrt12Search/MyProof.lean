import Sqrt12.Theorem12

/-!
# Private proof

This file names the development that proves the challenge. The guest kernel-checks
that development; of it, only the public modules reach the verifier.
-/

theorem ecdlp_sqrt12_search : ECSolve.Specification.SearchAt (Real.sqrt 12) :=
  Sqrt12.Theorem12.theorem_1_2_search
