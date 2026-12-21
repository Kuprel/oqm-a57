import A57.Powers.Conclusion

/-!
# Exactly the powers of two from four onwards

The choice of graph also prescribes the two degrees and all eigenvalue degrees.
-/
set_option autoImplicit false
noncomputable section
namespace A57
open Powers
open scoped Classical

theorem powers_of_two (k : ℕ) (hk : 2 ≤ k) :
    Powers.Achieved (2^k) (if k=2 then 1 else 2^(k-1)-2) := by
  have h := (panels (n := k-1) (by omega)).achieved.1
  have he : (low (k-1)).toNat = if k=2 then 1 else 2^(k-1)-2 := by
    unfold low
    have : (2:ℤ)^(k-1) = ((2^(k-1) : ℕ) : ℤ) := by push_cast; rfl
    rw [this]
    split_ifs <;> first | rfl | omega
  rw [he,Nat.sub_add_cancel (by omega : 1 ≤ k)] at h
  exact h

theorem power_orders (k : ℕ) : 0 < Sizes.number (2^k) 2 ↔ 2 ≤ k := by
  constructor
  · intro h
    have := TwoLayer.small h
    by_contra hh
    have : k=0 ∨ k=1 := by omega
    rcases this with rfl|rfl <;> simp_all
  · intro h
    have ht := (panels (n := k-1) (by omega)).achieved.2
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)] at ht

end A57
end
