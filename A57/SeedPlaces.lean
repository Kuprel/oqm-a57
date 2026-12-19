import A57.Seeds

/-!
# Places and row signs determined by the scalar data

Each homomorphism of the product to the reals sees exactly one factor.
At a fixed rational level every row is one signed version of the same
basic element, with one sign per field rather than one per embedding.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Order.Seed
open Matrix Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] (S : Seed V)

def flag (b : S.Index) : S.Ring := fun j => if j = b then 1 else 0

theorem flag_sum : ∑ b, S.flag b = 1 := by
  funext j
  simp [Finset.sum_apply,flag]

theorem single_factor (f : S.Ring →ₐ[ℚ] ℝ) : ∃! b, f (S.flag b) ≠ 0 := by
  have he : ∑ b, f (S.flag b) = 1 := by rw [← map_sum,flag_sum,map_one]
  obtain ⟨b,_,hb⟩ := exists_ne_zero_of_sum_ne_zero (ne_zero_of_eq_one he)
  refine ⟨b,hb,fun a ha => ?_⟩
  by_contra h
  have hz : S.flag a * S.flag b = 0 := by
    funext j
    by_cases hj : j = a <;> simp [flag,hj,h]
  exact mul_ne_zero ha hb (by rw [← map_mul,hz,map_zero])

def slot (f : S.Ring →ₐ[ℚ] ℝ) : S.Index := (S.single_factor f).choose

theorem sees (f : S.Ring →ₐ[ℚ] ℝ) (b : S.Index) (hb : S.slot f = b)
    {x y : S.Ring} (he : x b = y b) : f x = f y := by
  have hf : f (S.flag b) ≠ 0 := hb ▸ (S.single_factor f).choose_spec.1
  apply mul_left_cancel₀ hf
  rw [← map_mul,← map_mul]
  congr 1
  funext j
  by_cases hj : j = b
  · subst j
    simp [flag,he]
  · simp [flag,hj]

def canonical (b : S.Index) : S.Ring →ₐ[ℚ] ℝ :=
  (S.factor b).val.comp (Pi.evalAlgHom ℚ (fun i : S.Index => ↥(S.factor i)) b)

theorem separates (e : S.Places) {x y : S.Ring} (h : ∀ i, e i x = e i y) : x = y := by
  funext b
  obtain ⟨i,hi⟩ := e.surjective (S.canonical b)
  have hh := h i
  rw [hi] at hh
  exact Subtype.ext hh

theorem signed_row (e : S.Places) (u : V) (x : V → ℝ) (hx : x ∈ S.roots e)
    (hv : ∀ i, (x i)^2 = (e i (S.basic u))^2) :
    ∃ s, ∀ i, e i (S.signed u s) = x i := by
  obtain ⟨v,s,hs⟩ := (S.mem_roots e x).mp hx
  have he : S.signed v s ^ 2 = S.basic u ^ 2 := S.separates e (fun i => by
    rw [map_pow,map_pow,hs,hv])
  obtain ⟨t,ht⟩ := (S.signs u _).mp he
  exact ⟨t,fun i => by rw [ht,hs]⟩

theorem same_basic {u v : V} (h : S.t v = S.t u) : S.basic v = S.basic u := by
  funext b
  apply Subtype.ext
  change S.magnitude b v = S.magnitude b u
  rw [magnitude,magnitude,h]

/-- A field contributes at most one independent direction per level. -/
theorem row_sign (e : S.Places) {E : Diagram V} (hx : E.P.X = S.roots e)
    (hv : ∀ u i, (E.code.point u i)^2 = (e i (S.basic u))^2)
    {u v : V} (ht : S.t v = S.t u) (b : S.Index) :
    ∃ w : ℝ, w^2 = 1 ∧ ∀ i, S.slot (e i) = b →
      E.code.frame v i = w * E.code.frame u i := by
  have hr (a : V) := S.signed_row e a (E.code.point a) (hx ▸ E.point_mem a) (hv a)
  obtain ⟨s,hs⟩ := hr u
  obtain ⟨t,ht'⟩ := hr v
  by_cases he : t b = s b
  · refine ⟨1,one_pow _,fun i hi => ?_⟩
    have eq : E.code.point v i = E.code.point u i := by
      rw [← ht' i,← hs i]
      exact S.sees (e i) b hi (by simp only [signed,he,S.same_basic ht])
    simp [RootCode.frame,eq]
  · refine ⟨-1,by norm_num,fun i hi => ?_⟩
    have eq : E.code.point v i = -E.code.point u i := by
      rw [← ht' i,← hs i,← map_neg]
      apply S.sees (e i) b hi
      cases h₁ : s b <;> cases h₂ : t b <;> simp_all only [signed,Pi.neg_apply,S.same_basic ht,
        Bool.false_eq_true,if_false,if_true,neg_neg,not_true_eq_false]
    simp [RootCode.frame,eq]

end A57.Order.Seed
end
