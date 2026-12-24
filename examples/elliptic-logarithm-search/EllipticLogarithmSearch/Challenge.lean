import Review.formal.ProblemStatement

/-!
# Challenge: one agreed statement, proved by a development whose other modules take no
part in the verification

Public. The verifier builds this file; the prover's proof must state exactly this
theorem. The proposition is `EllipticLogarithm.statement`, declared in the single
module `Review.formal.ProblemStatement` of the development this example depends on,
which imports only Mathlib.

`EllipticLogarithm.statement` says a fixed deterministic Turing machine solves the
discrete logarithm, and the order of the base point, on every elliptic curve over
every finite field within `2 ^ (C * sqrt (b * log b))` steps and `(b+1)^D` cells of
tape, for fixed `C` and `D`, with `b` the bit length of the field cardinality; the
same two bounds hold with `b` replaced by the encoded input length. It is a bound on
every input, not an asymptotic one, and neither constant is pinned to any value. The
input encoding it quantifies over lives in the public environment, so it is trusted,
not re-checked.

Of the development's 880 modules, the verifier builds and trusts only this statement
module; the other 879 -- the encoding, the machine, and the complexity argument -- take
no part in the verification and are kernel-checked inside the guest.

This file takes no position on whether the theorem holds.
-/

theorem elliptic_logarithm_search : EllipticLogarithm.statement := sorry
