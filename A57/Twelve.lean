import A57.Twelve.Initial

/-!
# All orders three times a power of two from 192 onwards

This construction has two equally large states, distinguished by
the degrees. Every adjacency eigenvalue is simple and quadratic.
-/
set_option autoImplicit false
namespace A57

theorem three_orders (k : ℕ) (hk : 6 ≤ k) :
    A57.TwoLayer.Achieved (3*2^k) ∧ 0 < Sizes.number (3*2^k) 2 := by
  have h := (A57.Twelve.available (k-3) (by omega)).works
  rwa [Nat.sub_add_cancel (by omega : 3 ≤ k)] at h

end A57
