import A57.StateTheorems
import Mathlib.FieldTheory.Galois.Basic

/-!
# A rational spanning family of square roots

The relative extension is elementary abelian. Averaging an element with
square in the base field gives zero unless it already lies in the base
field. This isolates one square class without choosing its generators.
-/

set_option autoImplicit false
noncomputable section
namespace A57.Order.Quadratic
open Finset Polynomial
open scoped Classical
variable {V : Type*} [Fintype V] {L : Type*} [Field L] [CharZero L] [Algebra ℚ L]
  (F : IntermediateField ℚ L) (r : V → L)

structure Roots : Prop where
  sq_mem : ∀ u, (r u)^2 ∈ F
  spans : ∀ x : L, ∃ c : V → ℚ, x = ∑ u, (c u : L)*r u

omit [CharZero L] in
theorem fixed (a : L) (ha : a ∈ F) (γ : L ≃ₐ[F] L) : γ a = a :=
  γ.commutes ⟨a,ha⟩

omit [CharZero L] in
theorem sign (a : L) (ha : a^2 ∈ F) (γ : L ≃ₐ[F] L) :
    γ a = a ∨ γ a = -a :=
  sq_eq_sq_iff_eq_or_eq_neg.mp ((map_pow γ a 2).symm.trans (fixed F _ ha γ))

omit [CharZero L] in
theorem rat_mem (q : ℚ) : (q:L) ∈ (⊥ : Subalgebra F L) := by
  change (q:L) ∈ (algebraMap F L).range
  exact ⟨(q:F),map_ratCast _ q⟩

variable {F r}

omit [CharZero L] in
theorem Roots.galois (h : Roots F r) [FiniteDimensional ℚ L] : IsGalois F L := by
  let s : V → F := fun u => ⟨(r u)^2,h.sq_mem u⟩
  let p : F[X] := ∏ u, (X^2 - C (s u))
  have hn : p ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => X_pow_sub_C_ne_zero (by decide) _
  have hs : IsSplittingField F L p := by
    constructor
    · unfold p
      rw [Polynomial.map_prod]
      refine Splits.prod fun u _ => ?_
      rw [Polynomial.map_sub,Polynomial.map_pow,map_X,map_C]
      change (X^2 - C ((r u)^2)).Splits
      rw [map_pow,sq_sub_sq]
      exact (Splits.X_add_C _).mul (Splits.X_sub_C _)
    · refine top_unique fun x _ => ?_
      obtain ⟨c,rfl⟩ := h.spans x
      refine Subalgebra.sum_mem _ (fun u _ => Subalgebra.mul_mem _ ?_ ?_)
      · exact bot_le (a := Algebra.adjoin F (p.rootSet L)) (rat_mem F (c u))
      · apply Algebra.subset_adjoin
        rw [mem_rootSet_of_ne hn]
        unfold p
        rw [map_prod]
        refine prod_eq_zero (mem_univ u) ?_
        rw [map_sub,map_pow,aeval_X,aeval_C]
        exact sub_self ((r u)^2)
  let _ := hs
  exact isGalois_iff.mpr ⟨inferInstance,Normal.of_isSplittingField p⟩

omit [CharZero L] in
theorem Roots.involution (h : Roots F r) (γ : L ≃ₐ[F] L) : γ^2 = 1 := by
  rw [sq]
  ext x
  change γ (γ x) = x
  obtain ⟨c,rfl⟩ := h.spans x
  simp only [map_sum,map_mul,map_ratCast]
  refine sum_congr rfl fun u _ => ?_
  rcases sign F _ (h.sq_mem u) γ with e|e
  · rw [e,e]
  · rw [e,map_neg,e,neg_neg]

variable [FiniteDimensional ℚ L]

omit [CharZero L] in
theorem Roots.degree_power (h : Roots F r) :
    ∃ d : ℕ, Module.finrank F L = 2^d := by
  let _ := h.galois
  rw [← IsGalois.card_aut_eq_finrank]
  apply (IsPGroup.iff_card (p := 2)).mp
  exact fun γ => ⟨1,by simpa using h.involution γ⟩

theorem Roots.average (h : Roots F r) (a : L) (ha : a^2 ∈ F) :
    ∑ γ : L ≃ₐ[F] L, γ a = if a ∈ F then (Module.finrank F L:L)*a else 0 := by
  let _ := h.galois
  by_cases hf : a ∈ F
  · rw [if_pos hf,← IsGalois.card_aut_eq_finrank,Nat.card_eq_fintype_card]
    simp [fixed F a hf]
  · rw [if_neg hf]
    obtain ⟨σ,hσ⟩ : ∃ σ : L ≃ₐ[F] L, σ a ≠ a := by
      by_contra! he
      obtain ⟨y,hy⟩ := (IsGalois.mem_range_algebraMap_iff_fixed a).mpr he
      exact hf (hy ▸ y.property)
    have he := Equiv.sum_comp (Equiv.mulRight σ) (fun γ : L ≃ₐ[F] L => γ a)
    simp only [Equiv.coe_mulRight,AlgEquiv.mul_apply,(sign F _ ha σ).resolve_left hσ,
      map_neg,sum_neg_distrib] at he
    exact neg_eq_self.mp he

def part (F : IntermediateField ℚ L) (r : V → L) (y : L) :=
  univ.filter fun u => r u ≠ 0 ∧ y*r u ∈ F

theorem Roots.mass (h : Roots F r)
    (ho : ∀ γ : L ≃ₐ[F] L, γ ≠ 1 → ∑ u, r u * γ (r u) = 0)
    (y : L) (hy : y ≠ 0) (hy' : y^2 ∈ F) :
    (Module.finrank F L:L) * ∑ u ∈ part F r y, (r u)^2 = ∑ u, (r u)^2 := by
  apply mul_left_cancel₀ hy
  calc
    _ = ∑ u, r u * (∑ γ : L ≃ₐ[F] L, γ (y * r u)) := by
      rw [part,sum_filter,Finset.mul_sum,Finset.mul_sum]
      refine sum_congr rfl fun u _ => ?_
      rw [h.average _ (by rw [mul_pow]; exact F.mul_mem hy' (h.sq_mem u))]
      by_cases hu : r u = 0
      · simp [hu]
      simp only [hu,ne_eq,not_false_eq_true,true_and]
      split <;> ring
    _ = ∑ γ : L ≃ₐ[F] L, γ y * (∑ u, r u * γ (r u)) := by
      simp only [Finset.mul_sum,map_mul]
      rw [Finset.sum_comm]
      exact sum_congr rfl fun γ _ => sum_congr rfl fun u _ => by ring
    _ = _ := by
      rw [Finset.sum_eq_single_of_mem 1 (mem_univ _) (fun γ _ hn => by rw [ho γ hn,mul_zero])]
      simp only [AlgEquiv.one_apply,sq]

end A57.Order.Quadratic
end
