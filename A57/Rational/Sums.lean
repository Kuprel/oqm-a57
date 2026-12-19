import A57.Rational.Atoms

/-!
# Perpendicular assembly in at most n rounds

All intermediate results lie in the original ball. Each successful
addition uses a new perpendicular direction. No iteration over the
power set of the atoms is needed.
-/
set_option autoImplicit false
namespace A57.Compute
open A57.Search SpectralMixing SpectralMixing.Layers SpectralMixing.Layers.Exact
open A57.Order Matrix Finset Module

variable {V : Type*} [Fintype V] [DecidableEq V]

def Ortho (X Y : Matrix V V ℚ) := sizeSq (X+Y) = sizeSq X + sizeSq Y

instance (X : Matrix V V ℚ) : DecidablePred (Ortho X) := by
  intro Y
  unfold Ortho
  infer_instance

def grow (P : Finset (Matrix V V ℚ)) : ℕ → Finset (Matrix V V ℚ)
  | 0 => {0}
  | j+1 =>
    let S := grow P j
    S ∪ P.biUnion fun X => (S.filter (Ortho X)).image (X+·)

def sums (Z : Matrix V V ℚ) (p : Slots V) := grow (pieces (ball Z p)) (Fintype.card V)

noncomputable section
variable {Z X Y : Matrix V V ℚ} {p : Slots V} {Q : Matrix V V ℝ} {x y : V → ℝ}

theorem ortho_iff (hq : Qᵀ*Q = 1) (hx : liftMatrix X = form Q x)
    (hy : liftMatrix Y = form Q y) : Ortho X Y ↔ x ⬝ᵥ y = 0 := by
  have he : liftMatrix (X+Y) = form Q (x+y) := by rw [lift_add,hx,hy,map_add]
  rw [Ortho,← Rat.cast_inj (α := ℝ),Rat.cast_add,size_eq hq he,size_eq hq hx,size_eq hq hy,
    add_dotProduct,dotProduct_add,dotProduct_add,dotProduct_comm y x]
  constructor <;> intro h <;> linarith

omit [DecidableEq V] in
theorem clique_card {D : Marked V} {s : Finset (V → ℝ)} (h : D.Clique s) :
    s.card ≤ Fintype.card V := by
  classical
  have hi : LinearIndependent ℝ (fun i : ↥s => i.val) := by
    refine Fintype.linearIndependent_iff.mpr fun c hc i => ?_
    have eq := congrArg (fun z => i.val ⬝ᵥ z) hc
    simp only [dotProduct_zero,dotProduct_sum,dotProduct_smul,smul_eq_mul] at eq
    rw [sum_eq_single_of_mem i (mem_univ _)] at eq
    · exact (mul_eq_zero.mp eq).resolve_right
        (mt dotProduct_self_eq_zero.mp (h.1 i.val i.property).2.1)
    · intro j _ hj
      rw [h.2 i.property j.property (fun e => hj (Subtype.ext e.symm)),mul_zero]
  simpa only [Fintype.card_coe,finrank_pi] using hi.fintype_card_le_finrank

variable [Nonempty V] (a : Key (liftMatrix Z))

theorem grow_sound (h : valid Z p) {j : ℕ} (hm : X ∈ grow (pieces (ball Z p)) j) :
    ∃ x, liftMatrix X = form a.Q x ∧ (geometry a.orth).Nearest x := by
  induction j generalizing X with
  | zero =>
    rw [grow,mem_singleton] at hm
    exact ⟨0,by rw [hm,lift_zero,map_zero],by simp [Marked.Nearest]⟩
  | succ j ih =>
    rw [grow] at hm
    rcases mem_union.mp hm with hh|hh
    · exact ih hh
    obtain ⟨U,hU,hh⟩ := mem_biUnion.mp hh
    obtain ⟨W,hW,rfl⟩ := mem_image.mp hh
    obtain ⟨hw,ho⟩ := mem_filter.mp hW
    obtain ⟨u,hu,ha⟩ := piece_sound a h hU
    obtain ⟨w,he,hb⟩ := ih hw
    exact ⟨u+w,by rw [lift_add,hu,he,map_add],ha.1.add hb ((ortho_iff a.orth hu he).mp ho)⟩

theorem grow_complete (h : valid Z p) {j : ℕ} {s : Finset (V → ℝ)}
    (hs : (geometry a.orth).Clique s) (hj : s.card ≤ j) :
    ∃ X ∈ grow (pieces (ball Z p)) j, liftMatrix X = form a.Q (∑ z ∈ s, z) := by
  classical
  induction j generalizing s with
  | zero =>
    have he : s = ∅ := card_eq_zero.mp (by omega)
    exact ⟨0,by simp [grow],by simp [he,lift_zero]⟩
  | succ j ih =>
    rw [grow]
    rcases s.eq_empty_or_nonempty with he|hne
    · obtain ⟨X,hX,hx⟩ := ih hs (by simp [he])
      exact ⟨X,mem_union_left _ hX,hx⟩
    obtain ⟨x,hx⟩ := hne
    obtain ⟨X,hX,hxe⟩ := piece_complete a h (hs.1 x hx)
    have ht : (geometry a.orth).Clique (s.erase x) :=
      ⟨fun y hy => hs.1 y (mem_of_mem_erase hy),hs.2.mono (fun _ hy => mem_of_mem_erase hy)⟩
    obtain ⟨Y,hY,hye⟩ := ih ht (by rw [card_erase_of_mem hx]; omega)
    have ho : Ortho X Y := by
      rw [ortho_iff a.orth hxe hye,dotProduct_sum]
      exact sum_eq_zero fun y hy =>
        hs.2 hx (mem_of_mem_erase hy) (Ne.symm (mem_erase.mp hy).1)
    refine ⟨X+Y,mem_union_right _ (mem_biUnion.mpr ⟨X,hX,mem_image.mpr
      ⟨Y,mem_filter.mpr ⟨hY,ho⟩,rfl⟩⟩),?_⟩
    rw [lift_add,hxe,hye,← map_add,add_sum_erase s (fun z => z) hx]

include a in
theorem grow_subset (h : valid Z p) (j : ℕ) :
    grow (pieces (ball Z p)) j ⊆ ball Z p := by
  intro X hm
  obtain ⟨x,hx,hb⟩ := grow_sound a h hm
  obtain ⟨Y,hY,he⟩ := ball_complete a h hb.1 (nearest_bound a.orth hb)
  exact lift_injective (hx.trans he.symm) ▸ hY

theorem sums_iff (h : valid Z p) :
    X ∈ sums Z p ↔ ∃ x, liftMatrix X = form a.Q x ∧ (geometry a.orth).Built x := by
  constructor
  · intro hm
    obtain ⟨x,hx,hb⟩ := grow_sound a h hm
    exact ⟨x,hx,hb.built⟩
  · rintro ⟨x,hx,s,hs,rfl⟩
    obtain ⟨Y,hY,he⟩ := grow_complete a h hs (clique_card hs)
    exact lift_injective (hx.trans he.symm) ▸ hY

end
end A57.Compute
