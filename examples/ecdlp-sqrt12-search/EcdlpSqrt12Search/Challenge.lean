import ECSolve.Specification

/-!
# Challenge: one agreed statement, proved by a development the verifier mostly never sees

Public. The verifier builds this file; the prover's proof must state exactly this
theorem. The proposition is `ECSolve.Specification.SearchAt (Real.sqrt 12)`, declared in
the module `ECSolve.Specification` of the development this example depends on.

`SearchAt c` says one fixed deterministic Turing machine (Mathlib's `TM0`, a finite
transition table with no advice depending on the field) solves the discrete logarithm on
every elliptic curve over every finite field, the field given by a prime and a monic
irreducible polynomial: started on a tape holding the field, the curve and two points
`P`, `Q`, it halts with the least `j` such that `j • P = Q` on the tape, or with the code
for "none", within `t q` steps, where `q` is the field cardinality and the step bound `t`
has rate `c`: `log (t q) / sqrt (log q * log (log q))` tends to `c`, and for every
`ε > 0` eventually `t q ≤ exp ((c + ε) * sqrt (log q * log (log q)))`. Here `c` is
`sqrt 12`. The input and output encodings, the tape alphabet and the step count it
quantifies over live in the public environment, so they are trusted, not re-checked.

Of the development's 547 modules, 50 reach the verifier: this statement module and the
49 it imports. The other 497 -- the machine, its lowering to one tape and the running-time
argument -- stay with the prover and are kernel-checked inside the guest.

This file takes no position on whether the theorem holds.
-/

theorem ecdlp_sqrt12_search : ECSolve.Specification.SearchAt (Real.sqrt 12) := sorry
