import EthLib.Cryptography.Secp256k1.Curve

/-! Public definitions the nonce-reuse cost challenge mentions: a small model of a recovery
procedure over the scalar field `Fn` of secp256k1, with its value and its number of operations. -/

namespace NonceReuse

/-- A recovery procedure: field operations on the five public values `r`, `s₁`, `s₂`, `e₁`, `e₂`. -/
inductive Prog where
  | r | s₁ | s₂ | e₁ | e₂
  | add (a b : Prog) | sub (a b : Prog) | mul (a b : Prog) | inv (a : Prog)

open EthLib.Cryptography.Secp256k1 in
/-- The value a procedure computes from the five public values.

`add`, `sub` and `mul` are the operations of `Fn`, and `inv` is the inverse `Fn.inv` of EthLib. -/
def Prog.eval (r s₁ s₂ e₁ e₂ : Fn) : Prog → Fn
  | .r => r
  | .s₁ => s₁
  | .s₂ => s₂
  | .e₁ => e₁
  | .e₂ => e₂
  | .add a b => Prog.eval r s₁ s₂ e₁ e₂ a + Prog.eval r s₁ s₂ e₁ e₂ b
  | .sub a b => Prog.eval r s₁ s₂ e₁ e₂ a - Prog.eval r s₁ s₂ e₁ e₂ b
  | .mul a b => Prog.eval r s₁ s₂ e₁ e₂ a * Prog.eval r s₁ s₂ e₁ e₂ b
  | .inv a => Fn.inv (Prog.eval r s₁ s₂ e₁ e₂ a)

/-- The number of field operations a procedure performs: inputs cost 0, each operation 1. -/
def Prog.cost : Prog → Nat
  | .r | .s₁ | .s₂ | .e₁ | .e₂ => 0
  | .add a b | .sub a b | .mul a b => Prog.cost a + Prog.cost b + 1
  | .inv a => Prog.cost a + 1

end NonceReuse
