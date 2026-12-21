import A57.Parity.Plane
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# A quadratic relation on the walk vector
-/
set_option autoImplicit false
noncomputable section
namespace A57.Parity
open Finset Matrix
open scoped Classical

open SpectralMixing Module Submodule Polynomial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {K : Type*} [Field K]

def Step (G : SimpleGraph V) [DecidableRel G.Adj] (s p : K) : Prop :=
  let d := (G.adjMatrix K).mulVec 1
  (G.adjMatrix K).mulVec d = s • d + p • 1

namespace Model
variable (M : Model G K) (hr : (timeAverage G).rank ≤ 2)
include hr

theorem linear (i : V) (h : ∀ a : K, a • M.Q.col i ≠ 1) :
    ∃ a b : K, a • (1 : V → K) + b • M.Q.col i = (G.adjMatrix K).mulVec 1 := by
  let f := fun j : Fin 2 => j.val
  let S := span K (Set.range (joint G M.Q f).col)
  have hi : LinearIndependent K ![(1 : V → K),M.Q.col i] :=
    linearIndependent_fin2.mpr ⟨M.nonzero i,h⟩
  have hp : span K {(1 : V → K),M.Q.col i} ≤ S := by
    apply span_le.mpr
    rw [Set.insert_subset_iff,Set.singleton_subset_iff]
    constructor
    · apply subset_span
      refine ⟨Sum.inr 0,?_⟩
      change (G.adjMatrix K ^ 0).mulVec 1 = _
      rw [pow_zero,one_mulVec]
    · exact subset_span ⟨Sum.inl i,rfl⟩
  have he : span K {(1 : V → K),M.Q.col i} = S := by
    apply eq_of_le_of_finrank_eq hp
    apply le_antisymm (finrank_mono hp)
    rw [← Matrix.range_cons_cons_empty _ _ ![],finrank_span_eq_card hi,Fintype.card_fin]
    have hb := (M.bound f).trans hr
    rw [rank_eq_finrank_span_cols] at hb
    exact hb
  apply mem_span_pair.mp
  rw [he]
  apply subset_span
  refine ⟨Sum.inr 1,?_⟩
  change (G.adjMatrix K ^ 1).mulVec 1 = _
  rw [pow_one]

omit hr in
theorem only_value {i : V} (h : ∀ k, M.z k = M.z i) {x : V → K} {t : K}
    (hx : x ≠ 0) (he : (G.adjMatrix K).mulVec x = t • x) : t = M.z i := by
  have hv : Module.End.HasEigenvector (G.adjMatrix K).mulVecLin t x :=
    ⟨Module.End.mem_eigenspace_iff.mpr he,hx⟩
  have ht := (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mp
    (Module.End.hasEigenvalue_of_hasEigenvector hv)
  rw [charpoly_mulVecLin,M.factors,IsRoot.def] at ht
  simp only [eval_prod,eval_sub,eval_X,eval_C] at ht
  obtain ⟨j,_,hj⟩ := prod_eq_zero_iff.mp ht
  exact (sub_eq_zero.mp hj).trans (h j)

theorem one_value (i : V) :
    ∃ a : K, (G.adjMatrix K).mulVec
      ((G.adjMatrix K).mulVec 1 - M.z i • (1 : V → K)) =
      a • ((G.adjMatrix K).mulVec 1 - M.z i • (1 : V → K)) := by
  by_cases hn : ∃ a : K, a • M.Q.col i = 1
  · obtain ⟨a,ha⟩ := hn
    have he : (G.adjMatrix K).mulVec 1 = M.z i • (1 : V → K) := by
      rw [← ha,mulVec_smul,M.eigen,smul_comm]
    exact ⟨0,by rw [he,sub_self,mulVec_zero,smul_zero]⟩
  push Not at hn
  obtain ⟨a,b,he⟩ := M.linear hr i hn
  refine ⟨a,?_⟩
  rw [mulVec_sub,mulVec_smul]
  conv_lhs => lhs; rw [← he,mulVec_add,mulVec_smul,mulVec_smul,M.eigen]
  rw [← he]
  module

end Model

end A57.Parity
end
