import A57.Rational.Powers

/-!
# Coordinate minors of the power space

The square chart is an n-tuple of matrix entries. Its determinant
certifies both simplicity and injectivity of the chart.
-/
set_option autoImplicit false
namespace A57.Compute
open A57.Search SpectralMixing SpectralMixing.Layers SpectralMixing.Layers.Exact
open Matrix Finset Module Submodule

variable {V : Type*} [Fintype V] [DecidableEq V]
abbrev Slots (V : Type*) [Fintype V] := Index V → V × V

def chart (Z : Matrix V V ℚ) (p : Slots V) : Matrix (Index V) (Index V) ℚ :=
  Matrix.of fun j i => (Z^i.val) (p j).1 (p j).2

def valid (Z : Matrix V V ℚ) (p : Slots V) : Prop :=
  Zᵀ = Z ∧ exactDet (chart Z p) ≠ 0

instance (Z : Matrix V V ℚ) : DecidablePred (valid Z) := by
  intro p
  unfold valid
  infer_instance

noncomputable section
variable {Z : Matrix V V ℚ} {p : Slots V}

theorem chart_entry (Z : Matrix V V ℚ) (p : Slots V) (i j : Index V) :
    liftMatrix (chart Z p) j i = powers (liftMatrix Z) i (p j).1 (p j).2 := by
  rw [powers,← lift_pow]
  rfl

theorem chart_inj (h : valid Z p) :
    Function.Injective (liftMatrix (chart Z p)).mulVec := by
  rw [mulVec_injective_iff_isUnit,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,← det_cast,
    ← exactDet_eq]
  exact h.2

theorem chart_dot (Z : Matrix V V ℚ) (p : Slots V) (c : Index V → ℝ) (j : Index V) :
    (liftMatrix (chart Z p) *ᵥ c) j =
      (∑ i, c i • powers (liftMatrix Z) i) (p j).1 (p j).2 := by
  simp only [Matrix.mulVec,dotProduct,chart_entry,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem chart_unique (h : valid Z p) {X Y : Matrix V V ℝ}
    (hx : X ∈ generated (liftMatrix Z)) (hy : Y ∈ generated (liftMatrix Z))
    (he : ∀ j, X (p j).1 (p j).2 = Y (p j).1 (p j).2) : X = Y := by
  obtain ⟨c,rfl⟩ := (mem_span_range_iff_exists_fun ℝ).mp hx
  obtain ⟨d,rfl⟩ := (mem_span_range_iff_exists_fun ℝ).mp hy
  have hc : c = d := chart_inj h (funext fun j => by rw [chart_dot,chart_dot,he])
  rw [hc]

theorem chart_key [Nonempty V] (h : valid Z p) : Nonempty (Key (liftMatrix Z)) := by
  apply key_iff.mpr
  refine ⟨?_,Fintype.linearIndependent_iff.mpr ?_⟩
  · change (liftMatrix Z)ᵀ = _
    exact congrArg liftMatrix h.1
  · intro c hc
    have h0 : c = 0 := chart_inj h (by
      rw [Matrix.mulVec_zero]
      exact funext fun j => by rw [chart_dot,hc]; rfl)
    simp [h0]

theorem select_rows {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J ℝ) (hc : LinearIndependent ℝ A.col) :
    ∃ f : J → I, LinearIndependent ℝ (A.row ∘ f) := by
  classical
  obtain ⟨s,_,_,hs,hi⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty ℝ A.row) (Set.empty_subset (Set.univ : Set I))
  rw [Set.image_univ] at hs
  have he := le_antisymm (span_mono (Set.image_subset_range A.row s))
    (span_le.mpr hs : span ℝ (Set.range A.row) ≤ _)
  rw [Set.image_eq_range] at he
  have hi' : LinearIndependent ℝ (fun i : s => A.row i.val) := hi
  have hcard : Fintype.card J = Fintype.card s := by
    rw [← finrank_span_eq_card hc,← Matrix.rank_eq_finrank_span_cols,
      Matrix.rank_eq_finrank_span_row,← he,finrank_span_eq_card hi']
  let e := Fintype.equivOfCardEq hcard
  exact ⟨fun i => (e i).val,hi'.comp e e.injective⟩

theorem chart_exists [Nonempty V] (a : Key (liftMatrix Z)) : ∃ p, valid Z p := by
  let A : Matrix (V × V) (Index V) ℝ := Matrix.of fun v i =>
    powers (liftMatrix Z) i v.1 v.2
  obtain ⟨hs,hi⟩ := key_iff.mp (show Nonempty (Key (liftMatrix Z)) from ⟨a⟩)
  have hc : LinearIndependent ℝ A.col := by
    refine Fintype.linearIndependent_iff.mpr fun c h => Fintype.linearIndependent_iff.mp hi c ?_
    ext u v
    have e := congrFun h (u,v)
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul] at e
    rw [Matrix.sum_apply]
    exact e
  obtain ⟨p,hp⟩ := select_rows A hc
  refine ⟨p,lift_injective hs,?_⟩
  rw [exactDet_eq,det_cast,← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_rows_iff_isUnit]
  have he : (liftMatrix (chart Z p)).row = A.row ∘ p :=
    funext fun j => funext fun i => chart_entry Z p i j
  rwa [he]

end
end A57.Compute
