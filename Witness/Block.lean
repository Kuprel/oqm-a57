import Witness.Residues
import math.SpectralMixing
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.FinCases

/-! The quartic of one block and its four spectral lines. -/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open SpectralMixing Matrix Polynomial

abbrev Part := Fin 4

theorem at_two {α : Type*} {n : ℕ} (x : α) (v : Fin (n+2) → α) :
    vecCons x v 2 = v 1 := rfl

theorem at_three {α : Type*} {n : ℕ} (x : α) (v : Fin (n+3) → α) :
    vecCons x v 3 = v 2 := rfl

namespace Block
variable (B : Block)

def matrix : Matrix Part Part ℝ :=
  !![B.e, 0, B.a, B.b;
     0, B.e, B.c, B.d;
     B.a, B.c, B.e, 0;
     B.b, B.d, 0, B.e]

theorem hermitian : B.matrix.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrix]

def mode := modes B.hermitian

theorem mass_cast : (B.mass:ℝ) =
    (B.a:ℝ)^2 + (B.b:ℝ)^2 + (B.c:ℝ)^2 + (B.d:ℝ)^2 := by
  have he : (B.mass:ℤ) = B.a^2+B.b^2+B.c^2+B.d^2 := by
    simp [mass]
  exact_mod_cast he

theorem area_cast : (B.area:ℝ)^2 = ((B.a:ℝ)*B.d-B.b*B.c)^2 := by
  exact_mod_cast Int.natAbs_sq (B.a*B.d-B.b*B.c)

set_option maxHeartbeats 1200000 in
theorem eval (u : ℝ) :
    B.matrix.charpoly.eval u =
      (u-(B.e:ℝ))^4 - (B.mass:ℝ)*(u-(B.e:ℝ))^2 + (B.area:ℝ)^2 := by
  let x := u - (B.e:ℝ)
  let a := -(B.a:ℝ)
  let b := -(B.b:ℝ)
  let c := -(B.c:ℝ)
  let d := -(B.d:ℝ)
  let M : Matrix Part Part ℝ := !![x,0,a,b; 0,x,c,d; a,c,x,0; b,d,0,x]
  have eq : scalar Part u - B.matrix = M := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M,matrix,scalar_apply,x,a,b,c,d]
  have h₀ : M.submatrix Fin.succ (0 : Part).succAbove = !![x,c,d; c,x,0; d,0,x] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have h₂ : M.submatrix Fin.succ (2 : Part).succAbove = !![0,x,d; a,c,0; b,d,x] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have h₃ : M.submatrix Fin.succ (3 : Part).succAbove = !![0,x,c; a,c,x; b,d,0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [eval_charpoly,eq,det_succ_row_zero,B.mass_cast,B.area_cast,Fin.sum_univ_four,
      h₀,h₂,h₃]
  have h₁ : M 0 1 = 0 := rfl
  rw [h₁,mul_zero,zero_mul]
  norm_num [det_fin_three,M,a,b,c,d,x,at_two,at_three]
  ring

theorem evaluate (u : ℝ) : B.matrix.charpoly.eval u = aeval u B.polynomial := by
  rw [B.eval,polynomial,aeval_poly]
  push_cast
  rfl

theorem characteristic : B.matrix.charpoly = B.polynomial.map (algebraMap ℚ ℝ) := by
  apply Polynomial.funext
  intro u
  rw [B.evaluate,aeval_def,eval_map]

theorem root (i : Part) : B.matrix.charpoly.eval (B.mode.energy i) = 0 := by
  have hm : B.mode.energy i ∈ B.matrix.charpoly.roots := by
    rw [B.hermitian.roots_charpoly_eq_eigenvalues]
    apply Multiset.mem_map.mpr
    exact ⟨i,Finset.mem_univ i,by simp [mode,modes]⟩
  exact (Polynomial.mem_roots B.matrix.charpoly_monic.ne_zero).mp hm

theorem minimal (h : B.Valid) (i : Part) :
    minpoly ℚ (B.mode.energy i) = B.polynomial := by
  apply minpoly_eq h.nonsquare
  push_cast
  rw [← eval,root]

theorem algebraic (i : Part) : IsIntegral ℚ (B.mode.energy i) :=
  ⟨B.polynomial,monic _ _ _,(B.evaluate _).symm.trans (B.root i)⟩

theorem degree (h : B.Valid) (i : Part) : (minpoly ℚ (B.mode.energy i)).natDegree = 4 := by
  rw [B.minimal h,polynomial,four_deg]

theorem simple (h : B.Valid) : Function.Injective B.mode.energy := by
  apply (simple_roots B.hermitian).mp
  rw [B.characteristic,← B.minimal h 0]
  exact Polynomial.nodup_roots (minpoly.irreducible (B.algebraic 0)).separable.map

end Block
end A57.Witness
end
