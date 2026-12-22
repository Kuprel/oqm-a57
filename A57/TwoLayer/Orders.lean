import A57.TwoLayer.Actual
import A57.TwoLayer.Finish
import A57.TwoLayer.Fold

/-!
# Every exponent from a single starting table

The one-bit and two-bit constructions supply the two base cases.
Growing the table once reduces every remaining exponent by two.
-/
set_option autoImplicit false

namespace A57.TwoLayer

/-- A seed on m labels gives a graph on m times any power of two from four.
The two conclusions describe the walk and the labelled count, respectively. -/
theorem Seed.series {X : Type} [Fintype X] [DecidableEq X] (P : Seed X) (k : ℕ)
    (hk : 2 ≤ k) :
    Achieved (Fintype.card X * 2^k) ∧ 0 < Sizes.number (Fintype.card X * 2^k) 2 := by
  induction k using Nat.strong_induction_on generalizing X with
  | h k ih =>
    by_cases h₂ : k = 2
    · subst k
      have h := P.fold.actual
      rwa [two_card, show 2 * Fintype.card X * 2 = Fintype.card X * 2^2 by ring] at h
    by_cases h₃ : k = 3
    · subst k
      have h := P.board.actual
      rwa [four_card, show 4 * Fintype.card X * 2 = Fintype.card X * 2^3 by ring] at h
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have h := ih j (by omega) P.grow (by omega)
    rwa [four_card, show 4 * Fintype.card X * 2^j = Fintype.card X * 2^(j+2) by
      rw [pow_add]; ring] at h

end A57.TwoLayer
