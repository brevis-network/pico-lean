import EthLib.Cryptography.Proofs.Secp256k1.Curve

/-!
# Private proof: the secret key of `Q`

`d` was recovered from two ECDSA signatures that reuse a nonce (TEST key only).
This file stays with the prover; only the statement below is public.
-/

open EthLib.Cryptography EthLib.Cryptography.Secp256k1 EthLib.Cryptography.Secp256k1.Point

/-- Same as the challenge's `Q`, character for character. -/
def Q : Point := Point.affine 0xe03954a3148ceb7be85aaf8d3e71692556a1119130476b3fca41b64cf6d15db1 0xb7beee48f2a0abb891ba1d5905b5bc56e92f993e46b101dcea4a0a6c33426f8f

-- Rewriting to EthLib's Jacobian form first makes the kernel computation cheap
-- (`Fin p` arithmetic on GMP naturals); computing `mulNat` directly is far too costly.
-- `mulNat_eq_jacobian` lives in the module the Challenge imports, so it is public.
private theorem key_mul : Point.mulNat 0x2664334fdbafe9076613bd8413752dc19acc2539cd0ccc937994af1864016e39 Point.generator = Q := by
  rw [mulNat_eq_jacobian]; decide +kernel

theorem mul_owns : ∃ d : Nat, 0 < d ∧ Point.mulNat d Point.generator = Q :=
  ⟨_, by decide, key_mul⟩
