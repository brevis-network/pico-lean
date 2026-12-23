namespace Features

theorem unfold_private_theorem : (7 : Nat) = 7 := by sorry
theorem have_rfl_small : ∀ a : Nat, id (Nat.succ a) = Nat.succ a := by sorry
theorem have_rfl_big : ∀ a : Nat,
    id (Nat.pred (Nat.add a 1000000000)) = Nat.pred (Nat.add a 1000000000) := by sorry
theorem have_eta : ∀ (P : Prop) (c d : PLift P) (q : PLift P → Nat), q c = 0 → q d = 0 := by sorry
theorem string_literal : "ab" ++ "c" = "abc" := by sorry
theorem string_length : "hello, world".length = 12 := by sorry
theorem nat_literals : 2 ^ 64 % 1000000007 = 582344008 := by sorry
theorem nat_gcd : Nat.gcd 123456789012345678901234567890 987654321098765432109876543210 = 9000000000900000000090 := by sorry
theorem private_structure : ∀ a b : Nat, a + b = a + b := by sorry
theorem private_family : ∀ n : Nat, ∃ m : Nat, m = n := by sorry
theorem private_mutual : ∀ n : Nat, n = n := by sorry
theorem private_nested : (3 : Nat) = 3 := by sorry
theorem quotient : ∀ a b : Nat, a + b = b + a := by sorry
theorem proj_family : ∀ n : Nat, n = n := by sorry
theorem long_list : (1000 : Nat) = 1000 := by sorry
theorem deep_term : (0 : Nat) = 0 := by sorry
theorem universe_poly : ∀ a : Nat, a = a := by sorry
theorem wf_private : ∀ n : Nat, n ≤ n := by sorry
theorem classical : ∀ p : Prop, p ∨ ¬p := by sorry
theorem bitvec : (0xff#8 + 1#8 : BitVec 8) = 0#8 := by sorry

end Features
