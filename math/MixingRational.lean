import math.MixingPencil

/-!
# Exact rational completion from integer data

For each valid table the real completion obtained by linear inversion
actually has rational coefficients. The rational rules preserve each
edge score itself. Only comparisons of multipliers require compression.
-/

set_option autoImplicit false
noncomputable section
namespace SpectralMixing.Layers
open Matrix Module Submodule Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem palette_rational {M : Matrix V V ℝ} (hm : M ∈ palette V) (i j : V) :
    ∃ q : ℚ, M i j = (q : ℝ) := by
  obtain ⟨f,_,rfl⟩ := mem_image.mp hm
  have h := (f i j).property
  rcases mem_insert.mp h with h|h
  · exact ⟨-1,h.trans (by norm_num)⟩
  · obtain ⟨k,_,hk⟩ := mem_image.mp h
    exact ⟨k,hk.symm.trans (by norm_num)⟩

theorem project_space (f : Module.Dual ℚ ℝ)
    {S : Space V} (hs : S ∈ spaces V) {M : Matrix V V ℝ} (hm : M ∈ S) :
    (M.map fun x => (f x : ℝ)) ∈ S := by
  classical
  obtain ⟨P,hp,rfl⟩ := mem_image.mp hs
  let R := span ℝ (↑P : Set (Matrix V V ℝ))
  have step : ∀ c : ℝ, (M.map fun x => (f (c*x) : ℝ)) ∈ R := by
    induction hm using span_induction with
    | mem X hx =>
      intro c
      have he : (X.map fun x => (f (c*x) : ℝ)) = (f c : ℝ) • X := by
        ext i j
        obtain ⟨q,hq⟩ := palette_rational ((mem_powerset.mp hp) hx) i j
        rw [Matrix.map_apply,Matrix.smul_apply,hq,smul_eq_mul,mul_comm c,← Rat.smul_def,
          map_smul,smul_eq_mul,Rat.cast_mul,mul_comm]
      rw [he]
      exact R.smul_mem _ (subset_span hx)
    | zero =>
      intro c
      convert R.zero_mem using 1
      ext i j
      simp
    | add X Y _ _ hx hy =>
      intro c
      convert R.add_mem (hx c) (hy c) using 1
      ext i j
      simp [mul_add]
    | smul t X _ hx =>
      intro c
      convert hx (c*t) using 1
      ext i j
      simp [mul_assoc]
  simpa only [one_mul] using step 1

namespace Table.Valid
variable {T : Table V} (h : T.Valid)

theorem projected (w : T.Bits) :
    ((h.complete w).map fun x => (h.project x : ℝ)) = h.complete w := by
  let N := (h.complete w).map fun x => (h.project x : ℝ)
  have hn : N ∈ T.S := project_space h.project T.layers.property (h.in_space w)
  suffices (⟨N,hn⟩ : T.S) = ⟨h.complete w,h.in_space w⟩ from congrArg Subtype.val this
  apply h.independent
  funext e
  change (h.project (h.complete w e.val.1 e.val.2) : ℝ) = h.complete w e.val.1 e.val.2
  rw [h.at_pair w e]
  unfold assignment
  split
  · split <;> simp [h.project_one]
  · simp

theorem score_exact (w : T.Bits) (u v : V) :
    h.complete w u v = (total w (h.rules.edge u v) : ℝ) := by
  have hw : h.complete w u v = (h.project (h.complete w u v) : ℝ) :=
    congrArg (fun M => M u v) (h.projected w).symm
  rw [hw]
  exact congrArg (fun q : ℚ => (q : ℝ)) (total_apply h.project (h.score u v) w).symm

/-- The k-th coefficient matrix is the completion on the k-th unit bit. -/
theorem rational_unit (k : T.Free) (u v : V) :
    h.extend (Pi.single k 1) u v = (h.rules.edge u v k : ℝ) := by
  let w : T.Bits := fun e => decide (e = k)
  have hw : T.bits w = Pi.single k 1 := by
    ext e
    simp [Table.bits,w,Pi.single_apply]
  rw [← hw, h.extend_bits, h.score_exact, total]
  simp [w]

end Table.Valid
end SpectralMixing.Layers
end
