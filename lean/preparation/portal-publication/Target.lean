import Mathlib

noncomputable def campbell (n : ℕ) : ℕ :=
  ((Finset.range n).prod (Nat.nth Nat.Prime)) ^ 2 + 1

def wishpool_target_prop : Prop :=
  campbell 16 = 1062053250251407755176413469419400772901 ∧ Nat.Prime (campbell 16)
