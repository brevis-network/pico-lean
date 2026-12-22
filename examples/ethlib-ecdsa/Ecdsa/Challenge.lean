import EthLib.Cryptography.Proofs.Secp256k1.Curve

/-!
# Challenge: someone knows the secp256k1 secret key of `Q`

Public. The verifier builds this file; the prover's proof must state exactly this
theorem about exactly this `Q`. `Q` is a TEST key (generated for this sample).
-/

open EthLib.Cryptography EthLib.Cryptography.Secp256k1 EthLib.Cryptography.Secp256k1.Point

/-- The public key (affine point) of the test key. -/
def Q : Point := Point.affine 0xe03954a3148ceb7be85aaf8d3e71692556a1119130476b3fca41b64cf6d15db1 0xb7beee48f2a0abb891ba1d5905b5bc56e92f993e46b101dcea4a0a6c33426f8f

theorem mul_owns : ∃ d : Nat, 0 < d ∧ Point.mulNat d Point.generator = Q := sorry
