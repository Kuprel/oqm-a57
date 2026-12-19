import A57.Rational.Span

/-!
# Extraction from a rational key

This computation uses no spectral data as input. The exact output of
every key, including rejected keys, is the specified frame family.
-/
set_option autoImplicit false
namespace A57.Compute
open A57.Search SpectralMixing SpectralMixing.Layers SpectralMixing.Layers.Exact
open A57.Order Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

def Pass (Z X : Matrix V V ℚ) :=
  Covers X ∧ ∀ u, Include Z X u

instance (Z : Matrix V V ℚ) : DecidablePred (Pass Z) := by
  intro X
  unfold Pass
  infer_instance

def Ready (Z : Matrix V V ℚ) (p : Slots V) : Prop :=
  valid Z p ∧ ∃ a b, Line Z a b

instance (Z : Matrix V V ℚ) (p : Slots V) : Decidable (Ready Z p) := by
  unfold Ready
  infer_instance

def part (Z : Matrix V V ℚ) (p : Slots V) :=
  if Ready Z p then (sums Z p).filter (Pass Z) else ∅

def family (Z : Matrix V V ℚ) := univ.biUnion (part Z)

noncomputable section
open scoped Classical
variable {Z X : Matrix V V ℚ} {p : Slots V} {x : V → ℝ} [Nonempty V]
variable (a : Key (liftMatrix Z))

theorem selects_iff (hx : liftMatrix X = form a.Q x) (hb : (geometry a.orth).Built x) :
    Selects a.orth x ↔ (∃ u v, Line Z u v) ∧ Pass Z X := by
  simp only [Pass,line_iff,local_iff_test,key_space a]
  let D : Modes (liftMatrix X) := ⟨x,a.Q,a.orth,mul_eq_one_comm.mp a.orth,hx⟩
  constructor
  · rintro ⟨hs,_,hc⟩
    have hl := (local_iff D).mpr ((collision_iff a.Q x).mp hc)
    exact ⟨hs.line,(covers_iff a.orth hx hb hl).mpr hs.positive,hl⟩
  · rintro ⟨he,hh,hl⟩
    exact ⟨⟨(covers_iff a.orth hx hb hl).mp hh,he⟩,hb,
      (collision_iff a.Q x).mpr ((local_iff D).mp hl)⟩

theorem part_sound (hm : X ∈ part Z p) : liftMatrix X ∈ extract (liftMatrix Z) := by
  rw [part] at hm
  split at hm
  · rename_i hr
    obtain ⟨b⟩ := chart_key hr.1
    obtain ⟨hs,ht⟩ := mem_filter.mp hm
    obtain ⟨x,hx,hb⟩ := (sums_iff b hr.1).mp hs
    rw [extract_eq b,Key.family,matrices]
    exact mem_image.mpr ⟨x,(mem_family b.orth _).mpr
      ((selects_iff b hx hb).mpr ⟨hr.2,ht⟩),hx.symm⟩
  · exact (notMem_empty _ hm).elim

theorem part_complete (h : valid Z p) (hs : Selects a.orth x) :
    ∃ X ∈ part Z p, liftMatrix X = form a.Q x := by
  obtain ⟨s,hc,he⟩ := hs.2.1
  obtain ⟨X,hX,hx⟩ := grow_complete a h hc (clique_card hc)
  rw [he] at hx
  obtain ⟨hl,hp⟩ := (selects_iff a hx hs.2.1).mp hs
  rw [part,if_pos (show Ready Z p from ⟨h,hl⟩)]
  exact ⟨X,mem_filter.mpr ⟨hX,hp⟩,hx⟩

theorem family_eq (Z : Matrix V V ℚ) :
    (family Z).image liftMatrix = extract (liftMatrix Z) := by
  ext M
  constructor
  · intro h
    obtain ⟨X,hh,rfl⟩ := mem_image.mp h
    obtain ⟨_,_,hm⟩ := mem_biUnion.mp hh
    exact part_sound hm
  · intro h
    by_cases hh : Nonempty (Key (liftMatrix Z))
    · obtain ⟨b⟩ := hh
      rw [extract_eq b,Key.family,matrices] at h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      obtain ⟨p,hp⟩ := chart_exists b
      obtain ⟨X,hX,he⟩ := part_complete b hp ((mem_family b.orth _).mp hx)
      exact mem_image.mpr ⟨X,mem_biUnion.mpr ⟨p,mem_univ _,hX⟩,he⟩
    · rw [extract,dif_neg hh] at h
      exact (notMem_empty _ h).elim

theorem part_bound (Z : Matrix V V ℚ) (p : Slots V) :
    (part Z p).card ≤ (2*Fintype.card V+1)^Fintype.card V := by
  rw [part]
  split
  · rename_i hr
    obtain ⟨b⟩ := chart_key hr.1
    exact (card_filter_le _ _).trans ((card_le_card
      (grow_subset b hr.1 _)).trans (ball_bound Z p))
  · simp

theorem family_nonempty (Z : Matrix V V ℚ) :
    (family Z).Nonempty ↔ (extract (liftMatrix Z)).Nonempty := by
  rw [← family_eq,image_nonempty]

end
end A57.Compute
