import A57.Quadratic

/-!
# Each class supplies at least one base field's worth of levels

For any nonzero y with square in F, multiplication by y followed by
averaging shows that the rational span of the projected roots in this
class fills F. Equal squares need just one representative up to sign.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Order.Quadratic
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] {L : Type*} [Field L] [CharZero L]
  {F : IntermediateField ℚ L} {r : V → L} [FiniteDimensional ℚ L]

theorem Roots.spans_class (h : Roots F r) (y : L) (hy : y ≠ 0) (hy' : y^2 ∈ F)
    (t : F) : ∃ c : V → ℚ, t.val = ∑ u ∈ part F r y, (c u : L)*(y*r u) := by
  obtain ⟨c,hc⟩ := h.spans (t.val/y)
  have hpos : (Module.finrank F L:L) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := F) (M := L)).ne'
  refine ⟨c,mul_left_cancel₀ hpos ?_⟩
  calc
    _ = ∑ γ : L ≃ₐ[F] L, γ t.val := by
      rw [h.average _ (by rw [sq]; exact F.mul_mem t.property t.property),if_pos t.property]
    _ = ∑ u, (c u : L)*(∑ γ : L ≃ₐ[F] L, γ (y*r u)) := by
      have he : t.val = ∑ u, (c u : L) * (y*r u) := by
        calc
          t.val = y * (t.val/y) := (mul_div_cancel₀ _ hy).symm
          _ = _ := by
            rw [hc,Finset.mul_sum]
            exact sum_congr rfl fun u _ => by ring
      rw [he]
      simp only [map_sum,map_mul,map_ratCast,Finset.mul_sum]
      rw [sum_comm]
    _ = _ := by
      rw [part,sum_filter,Finset.mul_sum]
      refine sum_congr rfl fun u _ => ?_
      rw [h.average _ (by rw [mul_pow]; exact F.mul_mem hy' (h.sq_mem u))]
      by_cases he : r u = 0
      · simp [he]
      simp only [he,ne_eq,not_false_eq_true,true_and]
      split <;> ring

theorem Roots.many_levels (h : Roots F r) (y : L) (hy : y ≠ 0) (hy' : y^2 ∈ F)
    (t : V → ℚ) (ht : ∀ u v, t u = t v → (r u)^2 = (r v)^2) :
    Module.finrank ℚ F ≤ ((part F r y).image t).card := by
  let S := part F r y
  let I := S.image t
  have ex (i : ↥I) : ∃ u ∈ S, t u = i.val := mem_image.mp i.property
  choose rep hm he using ex
  let f : ↥I → F := fun i => ⟨y*r (rep i),(mem_filter.mp (hm i)).2.2⟩
  let W := Submodule.span ℚ (Set.range f)
  have one (u : V) (hu : u ∈ S) :
      (⟨y*r u,(mem_filter.mp hu).2.2⟩ : F) ∈ W := by
    let i : ↥I := ⟨t u,mem_image_of_mem t hu⟩
    have a : f i ∈ W := Submodule.subset_span (Set.mem_range_self i (f := f))
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (ht _ u (he i)) with e|e
    · have eq : (⟨y*r u,(mem_filter.mp hu).2.2⟩ : F) = f i :=
        Subtype.ext (congrArg (y * ·) e.symm)
      rwa [eq]
    · have eq : (⟨y*r u,(mem_filter.mp hu).2.2⟩ : F) = -(f i) := by
        apply Subtype.ext
        change y*r u = -(y*r (rep i))
        rw [e,mul_neg,neg_neg]
      rw [eq]
      exact W.neg_mem a
  have full : W = ⊤ := by
    refine top_unique fun x _ => ?_
    obtain ⟨c,hc⟩ := h.spans_class y hy hy' x
    let g (u : ↥S) : F := ⟨y*r u.val,(mem_filter.mp u.property).2.2⟩
    have eq : x = ∑ u : ↥S, c u.val • g u := by
      apply Subtype.ext
      rw [IntermediateField.coe_sum,hc,← Finset.sum_attach]
      change _ = ∑ u ∈ S.attach, _
      exact sum_congr rfl fun u _ => by simp [g,Rat.smul_def]
    rw [eq]
    exact W.sum_mem fun u _ => W.smul_mem _ (one _ u.property)
  simpa [I,S] using finrank_le_of_span_eq_top (v := f) full

end A57.Order.Quadratic
end
