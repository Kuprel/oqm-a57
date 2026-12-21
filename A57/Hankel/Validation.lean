import A57.Hankel.Moments
import A57.Hankel.Realization

/-!
# Every nonsingular pivot of a marked graph passes the preliminary tests

The walk columns explain all the identities. The marks are endpoints
in the physical average, which ensures that the computed points differ.
-/
set_option autoImplicit false
namespace A57.Hankel
open Matrix Finset A57.Boundary SpectralMixing SpectralMixing.Layers.Exact
variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {M X F : Mat V} {S : Space V} {q : Bool → V} {w : Word V} {p : Pivots V}

omit [Fintype V] [LinearOrder V] in
theorem adj_symm (G : SimpleGraph V) [DecidableRel G.Adj] : (G.adjMatrix ℚ)ᵀ = G.adjMatrix ℚ := by
  ext i j
  by_cases h : G.Adj i j
  · simp [SimpleGraph.adjMatrix_apply,h,h.symm]
  · simp [SimpleGraph.adjMatrix_apply,h,show ¬G.Adj j i from fun k => h k.symm]

omit [Fintype V] [LinearOrder V] in
theorem adj_integral (G : SimpleGraph V) [DecidableRel G.Adj] :
    integralMatrix (G.adjMatrix ℚ) := by
  intro i j
  by_cases h : G.Adj i j <;> simp [Whole,SimpleGraph.adjMatrix_apply,h]

namespace Model

variable (D : Model S M q X F)
include D

theorem inj : Function.Injective X.mulVec := fun u v h => by
  rw [← D.undo u,h,D.undo]

theorem pos : Positive S.B := by
  intro x hx
  have h : X *ᵥ x ≠ 0 := by
    intro e
    apply hx
    exact D.inj (by rw [e,mulVec_zero])
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  rw [← D.metric,metric_value,dotProduct]
  simp only [← sq]
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero hi⟩

theorem anchored (hT : S.B * S.T = S.C) (he : X = columns M q p) : S.Anchored p := by
  intro i
  apply D.inj
  rw [D.walk hT,mulVec_single_one,he,col_walk]

omit D in
theorem validate (h : walkRecord (G.adjMatrix ℝ) q = decode w)
    (hc : G.Connected) (hp : Endpoints (timeAverage G) q)
    (hd : (form w p false).det ≠ 0)
    (D : Model (space w p) (G.adjMatrix ℚ) q (columns (G.adjMatrix ℚ) q p) F) :
    (space w p).Valid w p ∧ Segment (space w p) F := by
  have he := A57.lift_adjacency G
  have ht := solve_space hd
  have hl := (D.mixing ht he).mpr hp
  have hs : (space w p).Bᵀ = (space w p).B := by
    rw [← D.metric,transpose_mul,transpose_transpose]
  refine ⟨⟨?_,hs,?_,integral_form w p false,integral_form w p true,
    (positive_iff hs).mpr D.pos,ht,?_,?_,D.anchored ht rfl,
    D.reproduce ht (by rw [he,h]),(D.linked_iff ht).mpr (cross_step he hc _ _),hl.1⟩,hl⟩
  · rw [exactDet_eq]
    exact hd
  · rw [← D.shifted,transpose_mul,transpose_mul,transpose_transpose,adj_symm,
      Matrix.mul_assoc]
  · rw [D.trace ht]
    simp [Matrix.trace,SimpleGraph.adjMatrix_apply]
  · rw [D.square ht,D.sum,trace_squares (adj_symm G)]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      by_cases e : G.Adj i j <;> simp [SimpleGraph.adjMatrix_apply,e]

end Model
end A57.Hankel
