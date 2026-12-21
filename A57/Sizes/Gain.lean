import A57.Hankel.Congruence

/-!
# How many dimensions are gained by adjoining columns?
-/
set_option autoImplicit false
noncomputable section
namespace A57.Sizes
open Finset Matrix
open scoped Classical

open Submodule Module

variable {I J V W : Type*} [Fintype V]

def append {R : Type*} (C : Matrix V I R) (D : Matrix V J R) : Matrix V (I ⊕ J) R :=
  of fun x => Sum.elim (C x) (D x)

omit [Fintype V] in
theorem append_col (C : Matrix V I ℝ) (D : Matrix V J ℝ) :
    (append C D).col = Sum.elim C.col D.col := by
  funext p
  cases p <;> rfl

theorem gain [Fintype I] [Fintype J] (C : Matrix V I ℝ) (D : Matrix V J ℝ)
    (P : (V → ℝ) →ₗ[ℝ] (W → ℝ))
    (h : LinearMap.ker P = span ℝ (Set.range C.col)) :
    (append C D).rank = C.rank + finrank ℝ (span ℝ (Set.range (P ∘ D.col))) := by
  let S := span ℝ (Set.range (append C D).col)
  have hs : S = LinearMap.ker P ⊔ span ℝ (Set.range D.col) := by
    rw [h,← span_union,← Set.Sum.elim_range,← append_col]
  have he : LinearMap.ker P ≤ S := by rw [hs]; exact le_sup_left
  have hn := (P.domRestrict S).finrank_range_add_finrank_ker
  rw [LinearMap.ker_domRestrict,LinearMap.range_domRestrict] at hn
  have heq : finrank ℝ (comap S.subtype (LinearMap.ker P)) = finrank ℝ (LinearMap.ker P) :=
    (submoduleOfEquivOfLe he).finrank_eq
  have hz : (LinearMap.ker P).map P = ⊥ := by
    refine eq_bot_iff.mpr ?_
    rintro _ ⟨x,hx,rfl⟩
    exact hx
  have hm : S.map P = span ℝ (Set.range (P ∘ D.col)) := by
    rw [hs,Submodule.map_sup,Submodule.map_span,← Set.range_comp,hz,bot_sup_eq]
  rw [hm,heq,h,add_comm] at hn
  rw [rank_eq_finrank_span_cols,rank_eq_finrank_span_cols]
  exact hn.symm

end A57.Sizes
end
