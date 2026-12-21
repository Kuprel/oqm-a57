import A57.TwoLayer.Connected

/-!
# The two states have different degrees
-/
set_option autoImplicit false
noncomputable section
namespace A57.TwoLayer
open Finset Matrix
open scoped Classical

open SpectralMixing A57.Witness A57.Witness.Word A57.Witness.Double
variable {X : Type} [Fintype X] [DecidableEq X]

namespace Board
variable (P : Board X)

variable [DecidableRel P.graph.Adj]

theorem valency (x : Vertex X) :
    (P.graph.degree x:ℝ) = (P.a P.F.origin:ℝ) + P.b P.F.origin +
       (x.2.val:ℝ) * P.h P.F.origin := by
  have he : (P.graph.adjMatrix ℝ *ᵥ Function.const _ 1) x = (P.graph.degree x:ℝ) := by
    rw [SimpleGraph.adjMatrix_mulVec_const_apply,mul_one]
  rw [← he,← P.adjacency,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,sum_comm]
  trans ∑ j, P.block P.F.origin x.2 j
  · refine sum_congr rfl fun j _ => ?_
    apply mul_left_cancel₀ (P.F.ne x.1 P.F.origin)
    rw [← P.acts,mul_sum]
    refine sum_congr rfl fun y _ => ?_
    simp only [Function.const_apply,mul_one,P.F.fixed y x.1]
    rw [mul_comm]
  · rw [Fin.sum_univ_two,block,entries]
    generalize x.2 = i
    fin_cases i <;> simp; ring

theorem different :
    P.data.feature.row (P.F.origin,0) ≠ P.data.feature.row (P.F.origin,1) := by
  apply P.data.degree_distinct
  intro he
  have h := congrArg (Nat.cast : ℕ → ℝ) he
  rw [P.valency,P.valency] at h
  have h0 : (P.h P.F.origin:ℝ) ≠ 0 := by
    have := (P.odd P.F.origin).2
    exact_mod_cast (by omega : P.h P.F.origin ≠ 0)
  simp [h0] at h

theorem rank : (timeAverage P.graph).rank = 2 := by
  have : Nonempty (Vertex X) := ⟨(P.F.origin,0)⟩
  rw [P.average,P.data.mixing_line]
  refine ⟨(P.F.origin,0),(P.F.origin,1),P.different,?_⟩
  rintro ⟨u,i⟩
  fin_cases i
  · refine ⟨0,?_⟩
    intro k
    simpa [Matrix.row] using
      congrFun (P.same_side (x := (u,0)) (y := (P.F.origin,0)) rfl) k
  · refine ⟨1,?_⟩
    intro k
    simpa [Matrix.row] using
      congrFun (P.same_side (x := (u,1)) (y := (P.F.origin,1)) rfl) k

theorem state (x y : Vertex X) :
    (timeAverage P.graph).row x = (timeAverage P.graph).row y ↔ x.2=y.2 := by
  rw [P.average,FourTypes.rows_iff]
  refine ⟨fun h => ?_, fun h => P.same_side h⟩
  have hx := P.same_side (x := (P.F.origin,x.2)) (y := x) rfl
  have hy := P.same_side (x := y) (y := (P.F.origin,y.2)) rfl
  have hh := hx.trans (h.trans hy)
  generalize x.2 = i, y.2 = j at hh ⊢
  fin_cases i <;> fin_cases j <;> first | rfl | exact (P.different hh).elim |
    exact (P.different hh.symm).elim

theorem count : (univ.image (timeAverage P.graph).row).card = 2 := by
  classical
  let f := fun i : Side => (timeAverage P.graph).row (P.F.origin,i)
  have hf : Function.Injective f := fun i j h => (P.state _ _).mp h
  have he : univ.image (timeAverage P.graph).row = univ.image f := by
    ext w
    simp only [mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x.2,(P.state _ _).mpr rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨(P.F.origin,i),rfl⟩
  rw [he,card_image_of_injective _ hf,card_univ,Fintype.card_fin]

end Board

end A57.TwoLayer
end
