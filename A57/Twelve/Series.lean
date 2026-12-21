import A57.TwoLayer.Actual
import A57.TwoLayer.Finish

/-!
# Iterating a starting code
-/
set_option autoImplicit false
noncomputable section
namespace A57.Twelve
open Finset Matrix
open scoped Classical

open SpectralMixing A57.Witness A57.Witness.Word A57.Witness.Double
open A57.TwoLayer
variable {X : Type} [Fintype X] [DecidableEq X]

def Started (n : ℕ) : Prop :=
  ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X), Fintype.card X = 2^n * 12 ∧
    Nonempty (Seed X)

def Available (n : ℕ) : Prop :=
  ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X), Fintype.card X = 2^n * 12 ∧
    Nonempty (Board X)

omit [DecidableEq X] in
theorem step_card {n : ℕ} (h : Fintype.card X = 2^n * 12) :
    Fintype.card (Plane × X) = 2^(n+2) * 12 := by
  rw [four_card,h,pow_add]
  ring

theorem Started.next {n : ℕ} (h : Started n) : Started (n+2) := by
  obtain ⟨X,_,_,hs,⟨P⟩⟩ := h
  exact ⟨Plane × X,inferInstance,inferInstance,step_card hs,⟨P.grow⟩⟩

theorem Started.close {n : ℕ} (h : Started n) : Available (n+2) := by
  obtain ⟨X,_,_,hs,⟨P⟩⟩ := h
  exact ⟨Plane × X,inferInstance,inferInstance,step_card hs,⟨P.board⟩⟩

theorem Available.works {n : ℕ} (h : Available n) :
    Achieved (3*2^(n+3)) ∧ 0 < Sizes.number (3*2^(n+3)) 2 := by
  obtain ⟨X,_,_,hs,⟨P⟩⟩ := h
  rw [show 3*2^(n+3)=Fintype.card X*2 by rw [hs,pow_add];ring]
  exact P.actual

end A57.Twelve
end
