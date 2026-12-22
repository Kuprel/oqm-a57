import A57.TwoLayer.Orders

/-!
# Graph orders and the two-layer construction

This interface forgets the extra conclusions about states and spectrum
when only existence at a specified order is needed.
-/
set_option autoImplicit false

namespace A57.Questions
open SpectralMixing A57.TwoLayer
open scoped Classical

def Occurs (n : ℕ) : Prop :=
  ∃ G : SimpleGraph (Fin n), G.Connected ∧ (timeAverage G).rank = 2

theorem count_test (n : ℕ) : Occurs n ↔ 0 < Sizes.number n 2 :=
  (Sizes.positive n 2).symm

theorem from_table {X : Type} [Fintype X] [DecidableEq X] (P : Seed X) (k : ℕ)
    (hk : 2 ≤ k) : Occurs (Fintype.card X * 2^k) :=
  (count_test _).mpr (P.series k hk).2

end A57.Questions
