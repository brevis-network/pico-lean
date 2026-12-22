import NonceReuseCost.Defs
import EthLib.Cryptography.Proofs.Secp256k1.Inverse
import Mathlib.Tactic.Ring

open EthLib.Cryptography.Secp256k1 Point NonceReuse in
/-- ECDSA nonce reuse on secp256k1 reveals the private key cheaply.

Two signatures are made as SEC 1 v2 §4.1.3 does, with one nonce `k` on the hash integers `e₁ ≠ e₂`:
`R = k G = (x, y)`, `r = x mod n`, and `s = k⁻¹ (e + r d)` with the inverse `Fn.inv` of EthLib.

One procedure of at most 7 operations of `Fn` on `r`, the two `s` and the two hash integers
returns the private key `d`. -/
theorem nonceReuse_gives_key_cost :
    ∃ p : Prog, p.cost ≤ 7 ∧
      ∀ (d k e₁ e₂ : Fn) (x y : Fp),
        mul k generator = .affine x y →
        let r : Fn := Fin.ofNat _ (x.val % Fn.modulus)
        r ≠ 0 → k ≠ 0 → e₁ ≠ e₂ →
        p.eval r (k.inv * (e₁ + r * d)) (k.inv * (e₂ + r * d)) e₁ e₂ = d := by
  sorry
