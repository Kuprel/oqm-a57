import A57.Rational.Coordinates

/-!
# Rational enumeration of the short integral spectra

Each nonsingular chart needs only (2n+1)^n right hand sides.
-/
set_option autoImplicit false
namespace A57.Compute
open A57.Search SpectralMixing SpectralMixing.Layers SpectralMixing.Layers.Exact
open A57.Order Matrix Finset Submodule

variable {V : Type*} [Fintype V] [DecidableEq V]
abbrev Input (V : Type*) [Fintype V] := Index V → Fin (2 * Fintype.card V + 1)

def rhs (b : Input V) (i : Index V) : ℚ := ((b i).val:ℚ) - Fintype.card V

def solve (A : Matrix (Index V) (Index V) ℚ) (b : Input V) : Index V → ℚ :=
  (exactDet A)⁻¹ • fun i => exactDet (A.updateCol i (rhs b))

def candidate (Z : Matrix V V ℚ) (p : Slots V) (b : Input V) :=
  ∑ i : Index V, solve (chart Z p) b i • (Z ^ i.val)

def sizeSq (X : Matrix V V ℚ) : ℚ := ∑ u, ∑ v, X u v ^ 2

def Small (X : Matrix V V ℚ) : Prop :=
  (∀ u, X u u = 0) ∧ (∀ u v, X u v = (⌊X u v⌋:ℚ)) ∧
    sizeSq X ≤ (Fintype.card V:ℚ)*(Fintype.card V-1:ℚ)

instance : DecidablePred (Small (V := V)) := by
  intro X
  unfold Small
  letI : Decidable (∀ u v, X u v = (⌊X u v⌋:ℚ)) :=
    @Fintype.decidableForallFintype V _ (fun u =>
      @Fintype.decidableForallFintype V (fun v => X u v = (⌊X u v⌋:ℚ)) (fun _ => inferInstance) _) _
  infer_instance

def slice (Z : Matrix V V ℚ) (A : Matrix (Index V) (Index V) ℚ) (b : Input V) :=
  withEntries (∑ i : Index V, solve A b i • (Z ^ i.val)) fun X => if Small X then {X} else (∅ : Finset _)

/-- Prescribe zero at diagonal slots before solving. -/
def inputs (p : Slots V) : Finset (Input V) :=
  univ.filter fun b => ∀ i, (p i).1 = (p i).2 → rhs b i = 0

def ball (Z : Matrix V V ℚ) (p : Slots V) :=
  withEntries (chart Z p) fun A => (inputs p).biUnion (slice Z A)

theorem ball_eq (Z : Matrix V V ℚ) (p : Slots V) :
    ball Z p = ((inputs p).image (candidate Z p)).filter Small := by
  rw [ball,withEntries_eq]
  ext M
  simp only [mem_biUnion,slice,withEntries_eq,mem_filter,mem_image]
  constructor
  · rintro ⟨b,hh,hb⟩
    split at hb
    · rename_i h
      rw [mem_singleton] at hb
      exact ⟨⟨b,hh,hb.symm⟩,hb.symm ▸ h⟩
    · exact (notMem_empty _ hb).elim
  · rintro ⟨⟨b,hh,rfl⟩,h⟩
    unfold candidate at h ⊢
    exact ⟨b,hh,by rw [if_pos h]; exact mem_singleton_self _⟩

theorem ball_bound (Z : Matrix V V ℚ) (p : Slots V) :
    (ball Z p).card ≤ (2*Fintype.card V+1)^Fintype.card V := by
  rw [ball_eq]
  apply (card_filter_le _ _).trans (card_image_le.trans _)
  apply (card_filter_le _ _).trans
  simp [Input,Index]

noncomputable section
variable {Z X : Matrix V V ℚ} {p : Slots V} {Q : Matrix V V ℝ} {x : V → ℝ}

theorem solved (h : valid Z p) (b : Input V) :
    chart Z p *ᵥ solve (chart Z p) b = rhs b := by
  have hd := h.2
  rw [exactDet_eq] at hd
  have he : solve (chart Z p) b = ((chart Z p).det)⁻¹ • (chart Z p).cramer (rhs b) := by
    ext i
    simp [solve,exactDet_eq,Matrix.cramer_apply]
  rw [he,mulVec_smul,Matrix.mulVec_cramer,inv_smul_smul₀ hd]

theorem at_slot (h : valid Z p) (b : Input V) (j : Index V) :
    candidate Z p b (p j).1 (p j).2 = rhs b j := by
  refine Eq.trans ?_ (congrFun (solved h b) j)
  rw [candidate,Matrix.sum_apply,Matrix.mulVec,dotProduct]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem candidate_mem (Z : Matrix V V ℚ) (p : Slots V) (b : Input V) :
    liftMatrix (candidate Z p b) ∈ generated (liftMatrix Z) := by
  apply (mem_span_range_iff_exists_fun ℝ).mpr
  refine ⟨fun i => (solve (chart Z p) b i:ℝ),?_⟩
  ext u v
  change _ = ((candidate Z p b u v:ℚ) : ℝ)
  rw [candidate,Matrix.sum_apply,Matrix.sum_apply,Rat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [powers,← lift_pow]
  exact (Rat.cast_mul _ _).symm

omit [DecidableEq V] in
theorem size_cast (X : Matrix V V ℚ) :
    (sizeSq X:ℝ) = ∑ u, ∑ v, liftMatrix X u v ^ 2 := by
  simp [sizeSq,liftMatrix]

theorem small_iff (hq : Qᵀ*Q = 1) (hx : liftMatrix X = form Q x) :
    Small X ↔ x ∈ spectrum Q ∧ x ⬝ᵥ x ≤ RootCode.limit V := by
  have he : (sizeSq X:ℝ) = x ⬝ᵥ x := by rw [size_cast,hx,metric_eq hq]
  change Small X ↔ ((∀ u, form Q x u u = 0) ∧ ∀ u v, whole (form Q x u v)) ∧ _
  rw [← hx,← he,RootCode.limit,Small,and_assoc]
  have hi (y : ℚ) : y = (⌊y⌋:ℚ) ↔ whole (y:ℝ) := by
    constructor
    · intro h
      exact ⟨⌊y⌋,by exact_mod_cast h⟩
    · rintro ⟨k,hk⟩
      have h : y = (k:ℚ) := by exact_mod_cast hk
      simp [h]
  simp only [liftMatrix,map_apply,Rat.coe_castHom,Rat.cast_eq_zero,hi]
  norm_cast

omit [DecidableEq V] in
theorem slot_input {r : ℝ} (hr : whole r) (he : r^2 ≤ RootCode.limit V) :
    ∃ b : Fin (2 * Fintype.card V + 1), ((b.val:ℚ) - Fintype.card V:ℚ) = r := by
  obtain ⟨k,rfl⟩ := hr
  let n := Fintype.card V
  have bound : k^2 ≤ (n:ℤ)*(n-1:ℤ) := by
    unfold RootCode.limit at he
    exact_mod_cast he
  have h0 : 0 ≤ k + (n:ℤ) := by nlinarith
  have h1 : k ≤ (n:ℤ) := by nlinarith
  exact ⟨⟨(k+n).toNat,by omega⟩,by exact_mod_cast (show ((k+n).toNat:ℤ) - n = k by omega)⟩

theorem input_exists (hq : Qᵀ*Q = 1) (hx : x ∈ spectrum Q) (he : x ⬝ᵥ x ≤ RootCode.limit V)
    (p : Slots V) : ∃ b : Input V, ∀ j, (rhs b j:ℝ) = form Q x (p j).1 (p j).2 := by
  have hh (u v : V) : (form Q x u v)^2 ≤ RootCode.limit V := by
    rw [metric_eq hq] at he
    exact (single_le_sum (s := univ) (f := fun w => (form Q x u w)^2)
      (fun _ _ => sq_nonneg _) (mem_univ v)).trans
      ((single_le_sum (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ u)).trans he)
  exact Classical.axiomOfChoice fun j => slot_input (hx.2 (p j).1 (p j).2) (hh _ _)

variable [Nonempty V] (a : Key (liftMatrix Z))

theorem ball_sound (hm : X ∈ ball Z p) :
    ∃ x, liftMatrix X = form a.Q x ∧ x ∈ spectrum a.Q ∧ x ⬝ᵥ x ≤ RootCode.limit V := by
  rw [ball_eq] at hm
  obtain ⟨hb,hs⟩ := mem_filter.mp hm
  obtain ⟨b,_,rfl⟩ := mem_image.mp hb
  have he := candidate_mem Z p b
  rw [key_space a] at he
  obtain ⟨x,hx⟩ := he
  exact ⟨x,hx.symm,(small_iff a.orth hx.symm).mp hs⟩

theorem ball_complete (h : valid Z p) (hx : x ∈ spectrum a.Q) (he : x ⬝ᵥ x ≤ RootCode.limit V) :
    ∃ X ∈ ball Z p, liftMatrix X = form a.Q x := by
  obtain ⟨b,hb⟩ := input_exists a.orth hx he p
  have hm : form a.Q x ∈ generated (liftMatrix Z) := by
    rw [key_space a]
    exact ⟨_,rfl⟩
  have eq := chart_unique h (candidate_mem Z p b) hm (fun j => by
    change (candidate Z p b (p j).1 (p j).2:ℝ) = _
    rw [at_slot h,hb])
  rw [ball_eq]
  have hi : b ∈ inputs p := by
    refine mem_filter.mpr ⟨mem_univ _,fun i h => ?_⟩
    rw [← Rat.cast_eq_zero (α := ℝ),hb,h,hx.1]
  exact ⟨_,mem_filter.mpr ⟨mem_image.mpr ⟨b,hi,rfl⟩,(small_iff a.orth eq).mpr ⟨hx,he⟩⟩,eq⟩

end
end A57.Compute
