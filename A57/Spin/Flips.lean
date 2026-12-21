import A57.Spin.Radicals

/-!
# All independent sign changes of the radicals
-/
set_option autoImplicit false
noncomputable section
namespace A57.Spin
open Finset Matrix
open scoped Classical

variable {I : Type} [Fintype I] (k : I ↪ ℕ)

abbrev GroupOf := Extension k ≃ₐ[ℚ] Extension k

theorem root_image (γ : GroupOf k) (i : I) :
    γ (root k i) = root k i ∨ γ (root k i) = -root k i := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← map_pow,root_sq,map_natCast]

theorem moves (s : Finset I) (hs : s.Nonempty) :
    ∃ γ : GroupOf k, γ (∏ i ∈ s, root k i) ≠ ∏ i ∈ s, root k i := by
  by_contra! he
  obtain ⟨q,hq⟩ := (IsGalois.mem_range_algebraMap_iff_fixed _).mpr he
  apply product_not_square k s hs
  refine ⟨q,(algebraMap ℚ (Extension k)).injective ?_⟩
  rw [map_natCast,map_mul,hq,← sq,← prod_pow,Nat.cast_prod]
  exact prod_congr rfl fun i _ => (root_sq _ _).symm

theorem radical_sum (s : Finset I) (hs : s.Nonempty) :
    (∑ γ : GroupOf k, γ (∏ i ∈ s, root k i)) = 0 := by
  let a := ∏ i ∈ s, root k i
  obtain ⟨σ,hσ⟩ := moves k s hs
  have he : σ a = -a := by
    apply Or.resolve_left _ hσ
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    simp only [← map_pow,← prod_pow,root_sq,map_prod,map_natCast]
  have ht := Equiv.sum_comp (Equiv.mulRight σ) (fun γ : GroupOf k => γ a)
  simp only [Equiv.coe_mulRight,AlgEquiv.mul_apply,he,map_neg,sum_neg_distrib] at ht
  exact neg_eq_self.mp ht

def pm (b : Bool) : ℤ := if b then -1 else 1

@[simp] theorem pm_sq (b : Bool) : pm b ^ 2 = 1 := by cases b <;> decide
@[simp] theorem pm_abs (b : Bool) : |pm b| = 1 := by cases b <;> decide
@[simp] theorem pm_ne (b : Bool) : pm b ≠ 0 := by cases b <;> decide
theorem pm_injective : Function.Injective pm := by decide

def hit (t : I → Bool) (γ : GroupOf k) (i : I) : Extension k :=
  (pm (t i) : Extension k) / root k i * γ (root k i)

theorem mass (t : I → Bool) :
    (∑ γ : GroupOf k, ∏ i, (hit k t γ i + 1)) = (Fintype.card (GroupOf k) : Extension k) := by
  simp only [prod_add_one]
  rw [sum_comm,sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
  · simp
  · intro s _ hs
    simp only [hit,prod_mul_distrib,← map_prod,← mul_sum,
      radical_sum k s (nonempty_iff_ne_empty.mpr hs),mul_zero]

theorem all_flips (t : I → Bool) :
    ∃ γ : GroupOf k, ∀ i, γ (root k i) = pm (t i) * root k i := by
  obtain ⟨γ,_,hγ⟩ : ∃ γ ∈ (univ : Finset (GroupOf k)), (∏ i, (hit k t γ i + 1)) ≠ 0 := by
    apply exists_ne_zero_of_sum_ne_zero
    rw [mass]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨γ,fun i => ?_⟩
  have hn := prod_ne_zero_iff.mp hγ i (mem_univ i)
  unfold hit at hn
  rcases root_image k γ i with h|h <;> cases hx : t i <;>
    simp [h,hx,pm,div_mul_cancel₀ _ (root_ne k i),root_ne k i] at hn ⊢

end A57.Spin
end
