import A57.Spin.Round

/-!
# Unboundedly many equal-size average states at rank two

The type A57.Spin.Achieved specifies a regular connected simple graph,
a simple adjacency spectrum, one root attaining the degree bound,
and the number and sizes of the distinct rows in the continuous-time limit.
-/
set_option autoImplicit false
namespace A57
open Spin

theorem unbounded_states (b : ℕ) : ∃ n s, b ≤ s ∧ Achieved n s :=
  unlimited b

theorem prescribed_states (r d : ℕ) (hr : 43 ≤ r) (hd : Odd d) :
    ∃ k₀, ∀ k ≥ k₀, Achieved (d*2^k) (2^r) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  exact Spin.arbitrary (by omega) hd

theorem many_orders (ε : ℝ) (he : 0 < ε) :
    ∃ R : ℕ, ∀ r ≥ R, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ S : Finset ℕ,
      (n:ℝ)^(1-ε) ≤ (S.card:ℝ) ∧ ∀ k ∈ S, k ≤ n ∧ Achieved k (2^r) := by
  obtain ⟨L,hL⟩ := Counting.many ε he
  refine ⟨L+1,?_⟩
  intro r hr
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  exact hL l (by omega)

end A57
