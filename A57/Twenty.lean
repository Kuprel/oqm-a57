import A57.Twenty.Table04
import A57.Twenty.Table05
import A57.TwoLayer.Orders

/-!
# The odd part five

One starting table over the Paley matrix of order twenty gives five times
two to the power k for every k from 9 onwards. Direct graphs on 640 and
1280 vertices supply the cases k = 7 and k = 8. Each graph has two equally
large states and every adjacency eigenvalue is simple and quadratic.
-/
set_option autoImplicit false
noncomputable section
namespace A57
open A57.Witness A57.TwoLayer

theorem Twenty.card : Fintype.card (Word 5 × Fin 20) = 640 := by
  simp [Word.card]

theorem five_direct :
    A57.TwoLayer.Achieved (5*2^8) ∧ 0 < Sizes.number (5*2^8) 2 := by
  obtain ⟨P⟩ := A57.Twelve.pathCertified A57.Witness.Twenty.matrix A57.Twenty.direct5
  have h := P.actual
  rwa [Twenty.card] at h

theorem five_first :
    A57.TwoLayer.Achieved (5*2^7) ∧ 0 < Sizes.number (5*2^7) 2 := by
  obtain ⟨P⟩ := A57.Twelve.pathCertified A57.Witness.Twenty.matrix A57.Twenty.direct4
  have h := P.actual
  rwa [show Fintype.card (Word 4 × Fin 20) = 320 by simp [Word.card]] at h

theorem five_orders (k : ℕ) (hk : 7 ≤ k) :
    A57.TwoLayer.Achieved (5*2^k) ∧ 0 < Sizes.number (5*2^k) 2 := by
  rcases (show k = 7 ∨ k = 8 ∨ 9 ≤ k by omega) with rfl|rfl|hk
  · exact five_first
  · exact five_direct
  obtain ⟨P⟩ := A57.Twelve.pathPrepared A57.Witness.Twenty.matrix
    (by norm_num [A57.TwoLayer.Wide]) A57.Twenty.seed5
  obtain ⟨i,rfl⟩ : ∃ i, k = i+7 := ⟨k-7,by omega⟩
  have h := P.series i (by omega)
  rw [Twenty.card] at h
  rwa [show 640*2^i = 5*2^(i+7) by ring] at h

end A57
end
