import Review.formal.ProblemProof

/-!
# Private proof

This file names the development that proves the challenge. The guest kernel-checks
that development; of it, only the statement reaches the verifier.
-/

theorem elliptic_logarithm_search : EllipticLogarithm.statement :=
  EllipticLogarithm.solution
