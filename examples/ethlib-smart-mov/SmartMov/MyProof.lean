import EthLib.Cryptography.Proofs.Secp256k1.Order

open EthLib.Cryptography.Secp256k1

/-- Private helper: the group order differs from the field size. -/
private theorem n_ne_p : Fn.modulus ≠ Fp.modulus := by decide

/-- Private helper: `p^k ≢ 1 (mod n)` for `1 ≤ k ≤ 100`, by kernel big-number reduction. -/
private theorem emb_gt_100 : ∀ j, j < 100 → Fp.modulus ^ (j + 1) % Fn.modulus ≠ 1 := by
  decide +kernel

theorem secp256k1_resists_smart_and_mov :
    Nat.card curve.Point ≠ Fp.modulus ∧
    ∀ j, j < 100 → Fp.modulus ^ (j + 1) % Nat.card curve.Point ≠ 1 := by
  rw [card_point]
  exact ⟨n_ne_p, emb_gt_100⟩
