import A57.Parity.Model

/-!
# Two different roots span the reduced space
-/
set_option autoImplicit false
noncomputable section
namespace A57.Parity
open Finset Matrix
open scoped Classical

open SpectralMixing Module Submodule Polynomial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {K : Type*} [Field K]
namespace Model
variable (M : Model G K)

variable (hr : (timeAverage G).rank ≤ 2) {i j : V} (hij : M.z i ≠ M.z j)
include hr hij

theorem only (k : V) : M.z k = M.z i ∨ M.z k = M.z j := by
  have hs : {M.z i,M.z j} ⊆ univ.image M.z := by
    simp [insert_subset_iff]
  have he := eq_of_subset_of_card_le hs
    (by rw [card_pair hij]; exact M.root_bound.trans hr)
  have hk := mem_image_of_mem M.z (mem_univ k)
  simpa only [← he,mem_insert,mem_singleton] using hk

theorem plane : span K {M.Q.col i,M.Q.col j} = M.space := by
  have hi : Function.Injective ![M.z i,M.z j] := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [hij,hij.symm]
  have h := Module.End.eigenvectors_linearIndependent' (G.adjMatrix K).mulVecLin
    _ hi ![M.Q.col i,M.Q.col j] (by
      intro k
      fin_cases k
      · exact M.direction i
      · exact M.direction j)
  have hs : span K {M.Q.col i,M.Q.col j} ≤ M.space := by
    apply span_le.mpr
    simp [Set.insert_subset_iff,M.col_mem]
  apply eq_of_le_of_finrank_eq hs
  apply le_antisymm (finrank_mono hs)
  rw [← Matrix.range_cons_cons_empty _ _ ![],finrank_span_eq_card h,Fintype.card_fin]
  exact M.dim_le.trans hr

theorem expression {x : V → K} (hx : x ∈ M.space) :
    ∃ a b : K, a • M.Q.col i + b • M.Q.col j = x :=
  mem_span_pair.mp (by rw [M.plane hr hij]; exact hx)

theorem unique
    (hi : M.Q.col i ⬝ᵥ M.Q.col i ≠ 0) (l : V) (he : M.z l = M.z i) : l = i := by
  by_contra h
  obtain ⟨a,b,hs⟩ := M.expression hr (he.symm ▸ hij : M.z l ≠ M.z j) (M.col_mem i)
  apply hi
  conv_lhs => lhs; rw [← hs]
  rw [add_dotProduct,smul_dotProduct,smul_dotProduct,M.perp h,M.perp (by
    rintro rfl; exact hij rfl),smul_zero,smul_zero,add_zero]

end Model

end A57.Parity
end
