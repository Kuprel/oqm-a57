import A57.Rational.Profile

/-!
# Testing local spectral separation by rational determinants

For each vertex choose a basis among the first n power columns of X.
Adjoining any of the first n power columns of Z must give a singular
Gram matrix. Repeating each column across a square matrix lets us
reuse the same exact Gram routine.
-/
set_option autoImplicit false
namespace A57.Compute
open A57.Search SpectralMixing SpectralMixing.Layers SpectralMixing.Layers.Exact
open Matrix Finset Submodule

variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]

def extendOne (B : I → Matrix V V ℚ) (Y : Matrix V V ℚ) : Option I → Matrix V V ℚ
  | none => Y
  | some i => B i

def dependent (B : I → Matrix V V ℚ) (s : Finset I) (Y : Matrix V V ℚ) :=
  gramDet (extendOne B Y) (insert none (s.image some)) = 0

instance (B : I → Matrix V V ℚ) (s : Finset I) (Y : Matrix V V ℚ) :
    Decidable (dependent B s Y) := by unfold dependent; infer_instance

def block (M : Matrix V V ℚ) (u : V) (i : Index V) : Matrix V V ℚ :=
  Matrix.of fun v _ => (M^i.val) v u

def Include (Z X : Matrix V V ℚ) (u : V) : Prop :=
  ∃ s : Finset (Index V), BasisTest (block X u) s ∧
    ∀ i, dependent (block X u) s (block Z u i)

instance (Z X : Matrix V V ℚ) (u : V) : Decidable (Include Z X u) := by
  unfold Include
  infer_instance

noncomputable section

omit [DecidableEq V] in
theorem dependent_iff [Fintype I] {B : I → Matrix V V ℚ} {s : Finset I}
    (h : BasisTest B s) (Y : Matrix V V ℚ) :
    dependent B s Y ↔ liftMatrix Y ∈ span ℝ (Set.range (liftMatrix ∘ B)) := by
  obtain ⟨hi,he⟩ := (basisTest_iff B s).mp h
  let f := liftMatrix ∘ extendOne B Y
  have hu : LinearIndepOn ℝ f (some '' (↑s : Set I)) :=
    LinearIndepOn.image_of_comp some f hi
  have hn : (none : Option I) ∉ some '' (↑s : Set I) := by simp
  rw [dependent,← not_ne_iff,gramDet_iff,coe_insert,coe_image,linearIndepOn_insert hn,
    and_iff_right hu,not_not,Set.image_image,← he]
  rfl

def view (u : V) : Matrix V V ℝ →ₗ[ℝ] Matrix V V ℝ where
  toFun M := Matrix.of fun v _ => M v u
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem view_space (X : Matrix V V ℚ) (u : V) :
    span ℝ (Set.range (liftMatrix ∘ block X u)) = (generated (liftMatrix X)).map (view u) := by
  have he : liftMatrix ∘ block X u = view u ∘ powers (liftMatrix X) := by
    funext i
    rw [Function.comp_apply,Function.comp_apply,powers,← lift_pow]
    rfl
  rw [he,Set.range_comp,generated,map_span]

theorem include_iff (Z X : Matrix V V ℚ) (u : V) :
    Include Z X u ↔
      (generated (liftMatrix Z)).map (view u) ≤ (generated (liftMatrix X)).map (view u) := by
  rw [← view_space,← view_space,span_le]
  constructor
  · rintro ⟨s,hs,h⟩ _ ⟨i,rfl⟩
    exact (dependent_iff hs _).mp (h i)
  · intro h
    obtain ⟨s,hs⟩ := basis_exists (block X u)
    exact ⟨s,hs,fun i => (dependent_iff hs _).mpr (h (Set.mem_range_self i))⟩

theorem local_iff_test (Z X : Matrix V V ℚ) :
    (∀ u, Include Z X u) ↔ Local (generated (liftMatrix Z)) (liftMatrix X) := by
  simp_rw [include_iff]
  constructor
  · intro h u B hb
    obtain ⟨A,ha,he⟩ := h u (show view u B ∈ (generated (liftMatrix Z)).map (view u)
      from ⟨_,hb,rfl⟩)
    obtain ⟨c,rfl⟩ := (mem_generated _).mp ha
    refine ⟨c,fun v => ?_⟩
    have e := congrArg (fun M : Matrix V V ℝ => M v u) he
    exact e
  · rintro h u _ ⟨B,hb,rfl⟩
    obtain ⟨c,hc⟩ := h u B hb
    exact ⟨_,(mem_generated _).mpr ⟨c,rfl⟩,Matrix.ext fun v _ => hc v⟩

end
end A57.Compute
