import NonceReuseCost.Defs
import EthLib.Cryptography.Proofs.Secp256k1.Inverse
import Mathlib.Tactic.Ring

/-- Private helper: the algebra of the recovery, in any field.

`s₂ e₁ - s₁ e₂ = k⁻¹ r d (e₁ - e₂)` and `r (s₁ - s₂) = r k⁻¹ (e₁ - e₂)`, which is not zero. -/
private theorem recover_eq {F : Type*} [Field F] {d k r e₁ e₂ s₁ s₂ : F}
    (hk : k ≠ 0) (hr : r ≠ 0) (he : e₁ ≠ e₂)
    (h₁ : s₁ = k⁻¹ * (e₁ + r * d)) (h₂ : s₂ = k⁻¹ * (e₂ + r * d)) :
    (s₂ * e₁ - s₁ * e₂) * (r * (s₁ - s₂))⁻¹ = d := by
  subst h₁ h₂
  have hden : r * (k⁻¹ * (e₁ + r * d) - k⁻¹ * (e₂ + r * d)) ≠ 0 := by
    have h : k⁻¹ * (e₁ + r * d) - k⁻¹ * (e₂ + r * d) = k⁻¹ * (e₁ - e₂) := by ring
    rw [h]
    exact mul_ne_zero hr (mul_ne_zero (inv_ne_zero hk) (sub_ne_zero.mpr he))
  exact (div_eq_mul_inv _ _).symm.trans ((div_eq_iff hden).mpr (by ring))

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
  -- The procedure: `(s₂ e₁ - s₁ e₂) (r (s₁ - s₂))⁻¹`, which is 7 operations, one of them `Fn.inv`.
  refine ⟨.mul (.sub (.mul .s₂ .e₁) (.mul .s₁ .e₂)) (.inv (.mul .r (.sub .s₁ .s₂))), by decide, ?_⟩
  intro d k e₁ e₂ x y _ r hr hk he
  -- The hypotheses, read in the field `ZMod n`.
  have hr' : Fn.toZMod r ≠ 0 := fun h => hr (Fn.toZMod.injective (h.trans Fn.toZMod_zero.symm))
  have hk' : Fn.toZMod k ≠ 0 := fun h => hk (Fn.toZMod.injective (h.trans Fn.toZMod_zero.symm))
  have he' : Fn.toZMod e₁ ≠ Fn.toZMod e₂ := fun h => he (Fn.toZMod.injective h)
  -- `Fn` is `ZMod n` as a ring, and `Fn.inv` is the inverse of that field.
  apply Fn.toZMod.injective
  simp only [Prog.eval, map_mul, map_add, Fn.toZMod_sub, Fn.toZMod_inv]
  exact recover_eq hk' hr' he' rfl rfl
