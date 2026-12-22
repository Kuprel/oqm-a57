import Witness.Doubling

/-!
# A Hadamard matrix of order twenty

The Paley matrix of the field with nineteen elements, checked with integer sums.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Matrix Finset

namespace Twenty

def entry (i j : Fin 20) : ℤ :=
  if i = 0 ∨ j = 0 ∨ (i.val + 19 - j.val) % 19 ∈ [1,4,5,6,7,9,11,16,17] then 1 else -1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem inner : ∀ i j, ∑ k : Fin 20, entry k i * entry k j = if i = j then (20:ℤ) else 0 := by
  decide +kernel

def matrix : Hadamard (Fin 20) where
  C := .of fun i j => (entry i j : ℝ)
  unit := 0
  ones i := by simp [entry]
  entry i j := by
    simp only [of_apply,entry]
    split <;> simp
  q := 10
  positive := by decide
  size := by simp
  inner i j := by
    have h := congrArg (Int.cast : ℤ → ℝ) (inner i j)
    norm_num [apply_ite] at h ⊢
    exact h

end Twenty

theorem Has.twenty : Has 20 :=
  ⟨Fin 20,inferInstance,inferInstance,⟨Twenty.matrix⟩,Fintype.card_fin 20⟩

end A57.Witness
end
