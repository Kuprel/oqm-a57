import A57.Sizes.Gain

/-!
# One commutator matrix and its diagonal extension
-/
set_option autoImplicit false
noncomputable section
namespace A57.Sizes
open Finset Matrix
open scoped Classical

open A57.Hankel SpectralMixing Submodule
variable {V : Type*} [DecidableEq V]

def cross {R : Type*} [Ring R] (A : Matrix V V R) :
    Matrix (V × V) (V × V) R :=
  of fun ij uv => (if uv.2 = ij.2 then A ij.1 uv.1 else 0) -
    (if uv.1 = ij.1 then A ij.2 uv.2 else 0)

def marks (V : Type*) [DecidableEq V] (R : Type*) [Zero R] [One R] :
    Matrix (V × V) V R :=
  of fun ij v => if v = ij.1 ∧ v = ij.2 then 1 else 0

def wide {R : Type*} [Ring R] (A : Matrix V V R) :=
  append (cross A) (marks V R)

def line (V : Type*) : Matrix V V ℝ ≃ₗ[ℝ] (V × V → ℝ) where
  toFun M p := M p.1 p.2
  invFun f := of fun i j => f (i,j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Fintype V] (A : Matrix V V ℝ)

theorem cross_entry (u v : V) :
    (cross A).col (u,v) = line V (delta A (single u v 1)) := by
  funext ⟨i,j⟩
  change _ = (A * single u v (1 : ℝ) - single u v (1 : ℝ) * Aᵀ : Matrix V V ℝ) i j
  by_cases hi : u = i <;> by_cases hj : v = j <;>
    simp [cross,Matrix.col,Matrix.mul_apply,single_apply,hi,hj]

theorem directions :
    span ℝ (Set.range (cross A).col) = LinearMap.range ((line V).toLinearMap ∘ₗ delta A) := by
  let d := (line V).toLinearMap ∘ₗ delta A
  refine le_antisymm (span_le.mpr ?_) ?_
  · rintro _ ⟨⟨u,v⟩,rfl⟩
    exact ⟨_,(cross_entry A u v).symm⟩
  · rintro _ ⟨Y,rfl⟩
    rw [matrix_eq_sum_single Y,map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    have h : d (single i j 1) ∈ span ℝ (Set.range (cross A).col) :=
      subset_span ⟨(i,j),cross_entry A i j⟩
    simpa only [← map_smul,Matrix.smul_single,smul_eq_mul,mul_one] using
      (span ℝ (Set.range (cross A).col)).smul_mem (Y i j) h

end A57.Sizes
end
