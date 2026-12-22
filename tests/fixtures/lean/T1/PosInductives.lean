namespace Foo

-- Positive: private mutual and nested inductives must check.
mutual
  private inductive Ev : Nat → Prop
    | zero : Ev 0
    | succ : Od n → Ev (n + 1)
  private inductive Od : Nat → Prop
    | succ : Ev n → Od (n + 1)
end

private inductive Tree where
  | node : List Tree → Tree

private def Tree.size : Tree → Nat
  | .node ts => 1 + (ts.attach.map fun ⟨t, _⟩ => t.size).sum

private theorem ev0 : Ev 0 := .zero
private theorem size_leaf : (Tree.node []).size = 1 := by simp [Tree.size]

theorem my_add_comm (a b : Nat) : a + b = b + a := by
  have _ := ev0
  have _ := size_leaf
  exact Nat.add_comm a b

end Foo
