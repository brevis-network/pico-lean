import EthLib.Cryptography.Proofs.Secp256k1.Order

open EthLib.Cryptography.Secp256k1

/-- secp256k1 resists two published transfer attacks on the ECDLP:
* Smart / Semaev–Satoh–Araki: the curve is not anomalous, `#E(𝔽_p) ≠ p`;
* MOV / Frey–Rück: the embedding degree of `#E(𝔽_p)` in `𝔽_p` exceeds 100. -/
theorem secp256k1_resists_smart_and_mov :
    Nat.card curve.Point ≠ Fp.modulus ∧
    ∀ j, j < 100 → Fp.modulus ^ (j + 1) % Nat.card curve.Point ≠ 1 := by
  sorry
