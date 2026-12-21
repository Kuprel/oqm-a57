import A57.Spin.Flips

/-!
# Separating signed sums and counting their conjugates
-/
set_option autoImplicit false
noncomputable section
namespace A57.Spin
open Finset Matrix
open scoped Classical

variable {I : Type} [Fintype I] (k : I ↪ ℕ)

def expression (e : ℤ) (a : I → ℤ) : Extension k :=
  e + ∑ i, (a i : Extension k) * root k i / 2

def wave (e : ℤ) (a : I → ℤ) : ℝ :=
  e + ∑ i, (a i : ℝ) * length (k i) / 2

theorem toReal (e : ℤ) (a : I → ℤ) :
    algebraMap (Extension k) ℝ (expression k e a) = wave k e a := by
  simp only [expression,map_add,map_intCast,map_sum,map_div₀,map_mul,map_ofNat]
  rfl

theorem conjugate (e : ℤ) (a : I → ℤ) (t : I → Bool) (γ : GroupOf k)
    (hg : ∀ i, γ (root k i) = pm (t i) * root k i) :
    γ (expression k e a) = expression k e (fun i => pm (t i) * a i) := by
  simp only [expression,map_add,map_sum,map_div₀,map_mul,map_ofNat,map_intCast,hg,Int.cast_mul]
  congr 1
  exact sum_congr rfl fun i _ => by ring

theorem isolate (e : ℤ) (a : I → ℤ) (i : I) (γ : GroupOf k)
    (hg : ∀ j, γ (root k j) = pm (decide (j = i)) * root k j) :
    expression k e a - γ (expression k e a) = a i * root k i := by
  rw [conjugate k e a (fun j => decide (j = i)) γ hg,expression,expression,
    add_sub_add_left_eq_sub,← sum_sub_distrib,sum_eq_single_of_mem i (mem_univ i)]
  · simp [pm]
    ring
  · exact fun j _ hj => by simp [pm,hj]

theorem same_expression {e f : ℤ} {a b : I → ℤ}
    (h : expression k e a = expression k f b) : e = f ∧ a = b := by
  have hab : a = b := by
    funext i
    obtain ⟨γ,hg⟩ := all_flips k (fun j => decide (j = i))
    have he := isolate k e a i γ hg
    rw [h,isolate k f b i γ hg] at he
    exact_mod_cast (mul_right_cancel₀ (root_ne k i) he.symm)
  subst b
  exact ⟨Int.cast_injective (α := Extension k) (add_right_cancel h),rfl⟩

theorem same_wave {e f : ℤ} {a b : I → ℤ}
    (h : wave k e a = wave k f b) : e = f ∧ a = b := by
  rw [← toReal,← toReal] at h
  exact same_expression k ((algebraMap (Extension k) ℝ).injective h)

theorem not_whole [Nonempty I] (e z : ℤ) (a : I → ℤ) (h : ∀ i, a i ≠ 0) :
    wave k e a ≠ z := by
  intro he
  have hf : wave k z (fun _ => 0) = z := by simp [wave]
  obtain ⟨i⟩ : Nonempty I := inferInstance
  exact h i (congrFun (same_wave k (he.trans hf.symm)).2 i)

open Polynomial

theorem high_degree (e : ℤ) (a : I → ℤ) (ha : ∀ i, a i ≠ 0) :
    (minpoly ℚ (wave k e a)).natDegree = 2^Fintype.card I := by
  rw [← toReal,minpoly.algebraMap_eq (algebraMap (Extension k) ℝ).injective]
  let f := fun (t : I → Bool) => expression k e (fun i => pm (t i) * a i)
  let x := expression k e a
  let p := minpoly ℚ x
  have hi : Function.Injective f := by
    intro t u h
    funext i
    exact pm_injective (mul_right_cancel₀ (ha i) (congrFun (same_expression k h).2 i))
  have hs : univ.image f ⊆ (p.aroots (Extension k)).toFinset := by
    rintro _ hx
    obtain ⟨t,_,rfl⟩ := mem_image.mp hx
    obtain ⟨γ,hg⟩ := all_flips k t
    rw [Multiset.mem_toFinset,mem_aroots]
    refine ⟨minpoly.ne_zero (IsIntegral.of_finite ℚ _),?_⟩
    unfold f p
    rw [← conjugate k e a t γ hg,← minpoly.algEquiv_eq γ (expression k e a)]
    exact minpoly.aeval _ _
  have hs' : (p.aroots (Extension k)).toFinset ⊆ univ.image f := by
    intro y hy
    rw [Multiset.mem_toFinset,mem_aroots] at hy
    have hi := IsIntegral.of_finite ℚ x
    have hm : minpoly ℚ y = minpoly ℚ x :=
      (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hi) hy.2 (minpoly.monic hi)).symm
    obtain ⟨γ,hγ⟩ := (Normal.minpoly_eq_iff_mem_orbit (Extension k)).mp hm
    let t := fun i => decide (γ (root k i) ≠ root k i)
    refine mem_image.mpr ⟨t,mem_univ _,?_⟩
    change γ x = y at hγ
    rw [← hγ]
    symm
    apply conjugate k e a t γ
    intro i
    by_cases h : γ (root k i) = root k i
    · simp [t,h,pm]
    · simpa [t,h,pm] using (root_image k γ i).resolve_left h
  have he := congrArg Finset.card (Subset.antisymm hs' hs)
  have hsep : p.Separable := IsGalois.separable ℚ x
  have hsplit : (p.map (algebraMap ℚ (Extension k))).Splits :=
    Normal.splits (inferInstance : Normal ℚ (Extension k)) x
  rw [card_image_of_injective _ hi,card_univ,Fintype.card_fun,Fintype.card_bool,
    Multiset.toFinset_card_of_nodup (nodup_roots hsep.map),
    ← hsplit.natDegree_eq_card_roots,natDegree_map] at he
  exact he

end A57.Spin
end
