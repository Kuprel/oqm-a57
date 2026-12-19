import A57.FourTest
import A57.Rational.Comparison

/-!
# An exact extraction with a repeated adjacency eigenvalue

The matrix below separates the two zero modes of the cycle. The
rational extractor on this fixed matrix returns exactly one result.
-/

set_option autoImplicit false
namespace A57.FourFrame
open Matrix Finset SpectralMixing.Layers SpectralMixing.Layers.Exact A57.Search

def key : Matrix I I ℚ := !![12,-12,1,1;-12,12,1,1;1,1,0,0;1,1,0,0]
def cycle : Matrix I I ℚ := !![0,0,1,1;0,0,1,1;1,1,0,0;1,1,0,0]
def matching : Matrix I I ℚ := !![0,1,0,0;1,0,0,0;0,0,0,1;0,0,1,0]

noncomputable section

@[local simp] private theorem vec2 {A : Type*} {n : ℕ} (x : A) (v : Fin (n+2) → A) :
    vecCons x v 2 = v 1 := rfl

@[local simp] private theorem vec3 {A : Type*} {n : ℕ} (x : A) (v : Fin (n+3) → A) :
    vecCons x v 3 = v 2 := rfl

def t : ℝ := Real.sqrt (1/2)
theorem norm : t^2 + 0^2 = (1/2:ℝ) := by
  rw [t,Real.sq_sqrt (by norm_num)]
  norm_num

def energies : I → ℝ := ![2,-2,24,0]
theorem simple : Function.Injective energies := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [energies,I,Fin.ext_iff]

set_option maxHeartbeats 900000 in
theorem key_eq : liftMatrix key = form (Q t 0) energies := by
  have ht : t^2 = 1/2 := by simpa using norm
  ext u v
  fin_cases u <;> fin_cases v <;>
    norm_num [entry,Fin.sum_univ_four,key,liftMatrix,Q,energies] <;> nlinarith [ht]

def diagonalization : Key (liftMatrix key) :=
  ⟨Q t 0,orth norm,energies,simple,key_eq⟩

open scoped Classical in
theorem extracted : Compute.family key = {cycle} := by
  have he := Compute.family_eq key
  have hc : liftMatrix cycle = M 0 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [cycle,liftMatrix,M]
  rw [extract_eq diagonalization,Key.family] at he
  change _ = Order.matrices (orth norm) at he
  rw [outputs norm,if_pos (mul_zero _),← hc] at he
  apply Finset.image_injective lift_injective
  rw [he,Finset.image_singleton]

end
end A57.FourFrame
