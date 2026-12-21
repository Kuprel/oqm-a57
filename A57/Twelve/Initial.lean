import A57.Twelve.Series
import A57.Twelve.Table03
import A57.Twelve.Table04
import A57.Twelve.Table13
import A57.Twelve.Table14

/-!
# The odd part three with both parities of the exponent
-/
set_option autoImplicit false
noncomputable section
namespace A57.Twelve
open Finset Matrix
open scoped Classical

open SpectralMixing A57.Witness A57.Witness.Word A57.Witness.Double
open A57.TwoLayer
variable {X : Type} [Fintype X] [DecidableEq X]

theorem started (n : ℕ) (hn : 3 ≤ n) : Started n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases e : n=3
    · subst n
      exact ⟨Word 3 × Fin 12,inferInstance,inferInstance,by simp,
        prepared A57.Witness.Twelve.matrix seed3⟩
    by_cases f : n=4
    · subst n
      exact ⟨Word 4 × Fin 12,inferInstance,inferInstance,by simp,
        prepared A57.Witness.Twelve.matrix seed4⟩
    have h := (ih (n-2) (by omega) (by omega)).next
    rwa [Nat.sub_add_cancel (by omega : 2 ≤ n)] at h

theorem available (n : ℕ) (hn : 3 ≤ n) : Available n := by
  by_cases e : n=3
  · subst n
    exact ⟨Word 3 × Fin 12,inferInstance,inferInstance,by simp,
      certified A57.Witness.Twelve.matrix direct3⟩
  by_cases f : n=4
  · subst n
    exact ⟨Word 4 × Fin 12,inferInstance,inferInstance,by simp,
      certified A57.Witness.Twelve.matrix direct4⟩
  have h := (started (n-2) (by omega)).close
  rwa [Nat.sub_add_cancel (by omega : 2 ≤ n)] at h

end A57.Twelve
end
