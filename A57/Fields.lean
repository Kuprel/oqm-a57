import A57.RationalAlgebra

/-!
# The totally real field at a coordinate

This is a field, not just the image as a subalgebra. The evaluations
of the vertex roots span it over the rationals. The whole field is
obtained by adjoining square roots of the affine rational-level data.
-/

set_option autoImplicit false
noncomputable section
namespace A57.Order.RootCode
open Matrix Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {C : RootCode V}
  {z : V → ℝ} (h : C.Keep z)

def field (i : V) : IntermediateField ℚ ℝ where
  toSubalgebra := (C.eval i).range
  inv_mem' := by
    rintro x ⟨y,rfl⟩
    exact ⟨⟨y.val⁻¹,pseudoinverse h y.property⟩,rfl⟩

def onto (i : V) : C.K →ₐ[ℚ] field h i := (C.eval i).rangeRestrict

theorem onto_surjective (i : V) : Function.Surjective (onto h i) :=
  (C.eval i).rangeRestrict_surjective

theorem finite_field (i : V) : Module.Finite ℚ (field h i) := by
  let _ := finite_K h
  exact Module.Finite.of_surjective (onto h i).toLinearMap (onto_surjective h i)

theorem totally_real (i : V) (φ : field h i →ₐ[ℚ] ℂ) :
    ∃ j : V, ∀ x : C.K, φ (onto h i x) = (x.val j : ℂ) := by
  obtain ⟨j,hj⟩ := (all_places h).2 (φ.comp (onto h i))
  exact ⟨j,fun x => (DFunLike.congr_fun hj x).symm⟩

theorem real_images (i : V) (φ : field h i →ₐ[ℚ] ℂ) (x : field h i) :
    ∃ r : ℝ, φ x = (r:ℂ) := by
  obtain ⟨j,hj⟩ := totally_real h i φ
  obtain ⟨y,rfl⟩ := onto_surjective h i x
  exact ⟨y.val j,hj y⟩

theorem point_in_field (i u : V) : C.point u i ∈ field h i :=
  ⟨qpoint h u,rfl⟩

theorem span_field (i : V) (x : ℝ) :
    x ∈ field h i ↔ ∃ a : V → ℚ, x = ∑ u, (a u:ℝ)*C.point u i := by
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨a,ha⟩ := (mem_K h).mp y.property
    exact ⟨a,ha i⟩
  · rintro ⟨a,rfl⟩
    exact ⟨synth h a,synth_apply h a i⟩

theorem generated_field (i : V) :
    field h i = IntermediateField.adjoin ℚ (Set.range fun u => |C.point u i|) := by
  let F := IntermediateField.adjoin ℚ (Set.range fun u => |C.point u i|)
  apply le_antisymm
  · intro x hx
    obtain ⟨a,rfl⟩ := (span_field h i x).mp hx
    refine F.sum_mem (fun u _ => F.mul_mem ?_ ?_)
    · simp
    · have he : |C.point u i| ∈ F := IntermediateField.subset_adjoin ℚ _ ⟨u,rfl⟩
      rcases le_total 0 (C.point u i) with hu|hu
      · rwa [abs_of_nonneg hu] at he
      · rw [abs_of_nonpos hu] at he
        simpa using F.neg_mem he
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨u,rfl⟩
    change |C.point u i| ∈ field h i
    have he := point_in_field h i u
    rcases le_total 0 (C.point u i) with hu|hu
    · rw [abs_of_nonneg hu]
      exact he
    · rw [abs_of_nonpos hu]
      exact (field h i).neg_mem he

def levels (u : V) : ℚ := (rational_levels h u).choose

theorem levels_spec (u : V) :
    0 ≤ levels h u ∧ levels h u ≤ 1 ∧ C.At u (levels h u : ℝ) :=
  (rational_levels h u).choose_spec

omit [DecidableEq V] in
theorem at_unique {u : V} {s t : ℝ} (hs : C.At u s) (ht : C.At u t) : s = t := by
  obtain ⟨i,hi⟩ := C.varies
  apply mul_right_cancel₀ (sub_ne_zero.mpr hi)
  linear_combination hs i - ht i

theorem left_level : levels h C.a = 0 := by
  have ht := (levels_spec h C.a).2.2
  have hu : C.At C.a 0 := by intro i; ring
  exact_mod_cast (at_unique ht hu)

theorem right_level : levels h C.b = 1 := by
  have ht := (levels_spec h C.b).2.2
  have hu : C.At C.b 1 := by intro i; ring
  exact_mod_cast (at_unique ht hu)

/-- A finite ratio, or none for the factor invisible at the left endpoint. -/
def ratio (C : RootCode V) (i : V) : Option ℝ :=
  if C.point C.a i = 0 then none else some ((C.point C.b i)^2)

def radicand (r : Option ℝ) (t : ℚ) : ℝ :=
  match r with
  | none => (t:ℝ)
  | some x => 1 - (t:ℝ) + (t:ℝ)*x

theorem square_eq (i u : V) :
    (C.point u i)^2 = radicand (C.ratio i) (levels h u) := by
  rw [(levels_spec h u).2.2 i]
  rcases C.pivot i with e|e
  · simp [ratio,e,radicand]
  · simp [ratio,e.1,e.2,radicand]

theorem radical_field (i : V) : field h i = IntermediateField.adjoin ℚ
    (Set.range fun u => Real.sqrt (radicand (C.ratio i) (levels h u))) := by
  rw [generated_field]
  simp only [← square_eq h,Real.sqrt_sq_eq_abs]

theorem nonnegative_conjugates (i : V) (r : ℝ) (hr : C.ratio i = some r) :
    ∃ e : r ∈ field h i, ∀ φ : field h i →ₐ[ℚ] ℂ,
      ∃ t : ℝ, 0 ≤ t ∧ φ ⟨r,e⟩ = (t:ℂ) := by
  unfold ratio at hr
  split at hr
  · contradiction
  · obtain rfl := Option.some.inj hr
    have he := (field h i).pow_mem (point_in_field h i C.b) 2
    refine ⟨he,fun φ => ?_⟩
    let y : field h i := ⟨C.point C.b i,point_in_field h i C.b⟩
    obtain ⟨t,ht⟩ := real_images h i φ y
    refine ⟨t^2,sq_nonneg _,?_⟩
    change φ (y^2) = _
    rw [map_pow,ht,Complex.ofReal_pow]

end A57.Order.RootCode
end
