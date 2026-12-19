import A57.Rational.Ball

/-!
# Strict shortest pairs and orientation

The comparison set is finite even when the full multiplier lattice is
unbounded. A failed strict comparison always has a short witness.
-/
set_option autoImplicit false
namespace A57.Compute
open A57.Search SpectralMixing SpectralMixing.Layers SpectralMixing.Layers.Exact
open A57.Order Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

def total (X : Matrix V V ℚ) := ∑ u, ∑ v, X u v

def pairs (B : Finset (Matrix V V ℚ)) :=
  B.filter fun X => X ≠ 0 ∧ ∀ Y ∈ B, Y ≠ 0 → Y ≠ X →
    sizeSq X < sizeSq (X - (Y+Y))

def pieces (B : Finset (Matrix V V ℚ)) :=
  (pairs B).filter fun X => total X = sizeSq X

noncomputable section
variable {Z X Y : Matrix V V ℚ} {p : Slots V} {Q : Matrix V V ℝ} {x y : V → ℝ}

omit [Fintype V] [DecidableEq V] in
theorem lift_add (X Y : Matrix V V ℚ) :
    liftMatrix (X+Y) = liftMatrix X + liftMatrix Y := by
  ext u v
  simp [liftMatrix]

omit [Fintype V] [DecidableEq V] in
theorem lift_zero : liftMatrix (0 : Matrix V V ℚ) = 0 := by
  ext u v
  simp [liftMatrix]

theorem size_eq (hq : Qᵀ*Q = 1) (hx : liftMatrix X = form Q x) :
    (sizeSq X:ℝ) = x ⬝ᵥ x := by rw [size_cast,hx,metric_eq hq]

theorem mark_cast (hx : liftMatrix X = form Q x) :
    (total X:ℝ) = squaredSums Q ⬝ᵥ x := by
  rw [mark_eq,← hx]
  simp [total,liftMatrix]

theorem zero_iff (hq : Qᵀ*Q = 1) (hx : liftMatrix X = form Q x) :
    X = 0 ↔ x = 0 := by
  rw [← lift_injective.eq_iff,lift_zero,hx,← map_zero (form Q),(form_injective hq).eq_iff]

theorem same_iff (hq : Qᵀ*Q = 1) (hx : liftMatrix X = form Q x) (hy : liftMatrix Y = form Q y) :
    Y = X ↔ y = x := by
  rw [← lift_injective.eq_iff,hx,hy,(form_injective hq).eq_iff]

theorem compare_iff (hq : Qᵀ*Q = 1) (hx : liftMatrix X = form Q x)
    (hy : liftMatrix Y = form Q y) :
    sizeSq X < sizeSq (X - (Y+Y)) ↔ x ⬝ᵥ x < (x-(y+y)) ⬝ᵥ (x-(y+y)) := by
  have h : liftMatrix (X-(Y+Y)) = form Q (x-(y+y)) := by
    rw [lift_sub,lift_add,hx,hy,map_sub,map_add]
  rw [← Rat.cast_lt (K := ℝ),size_eq hq hx,size_eq hq h]

theorem nearest_bound (hq : Qᵀ*Q = 1) (h : (geometry hq).Nearest x) :
    x ⬝ᵥ x ≤ RootCode.limit V := by
  have hp := (clique_iff hq x).mp h.built
  rw [metric_eq hq]
  calc
    _ ≤ ∑ u : V, ∑ v : V, ((1:ℝ) - if v = u then 1 else 0) := by
      refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
      by_cases he : v = u
      · subst v
        simp [hp.1]
      · rcases hp.2 u v with e|e <;> simp [e,he]
    _ = RootCode.limit V := by simp [sum_sub_distrib,RootCode.limit,mul_sub]

variable [Nonempty V] (a : Key (liftMatrix Z))

theorem piece_sound (h : valid Z p) (hm : X ∈ pieces (ball Z p)) :
    ∃ x, liftMatrix X = form a.Q x ∧ (geometry a.orth).Atom x := by
  obtain ⟨hp,ht⟩ := mem_filter.mp hm
  obtain ⟨hb,hne,hc⟩ := mem_filter.mp hp
  obtain ⟨x,hx,hxl,he⟩ := ball_sound a hb
  have ht' : squaredSums a.Q ⬝ᵥ x = x ⬝ᵥ x := by
    rw [← mark_cast hx,← size_eq a.orth hx,ht]
  refine ⟨x,hx,⟨hxl,ht'⟩,mt (zero_iff a.orth hx).mpr hne,?_⟩
  intro y hy hn hxy
  by_contra! hh
  have hp : 0 ≤ (x-y) ⬝ᵥ (x-y) := sum_nonneg fun _ _ => mul_self_nonneg _
  have hle : y ⬝ᵥ y ≤ x ⬝ᵥ x := by
    simp only [sub_dotProduct,add_dotProduct,dotProduct_add,dotProduct_sub,dotProduct_comm y x]
      at hh hp
    linarith
  obtain ⟨Y,hY,hy'⟩ := ball_complete a h hy (hle.trans he)
  have hlt := hc Y hY (mt (zero_iff a.orth hy').mp hn) (mt (same_iff a.orth hx hy').mp hxy)
  exact ((compare_iff a.orth hx hy').mp hlt).not_ge hh

theorem piece_complete (h : valid Z p) (hm : (geometry a.orth).Atom x) :
    ∃ X ∈ pieces (ball Z p), liftMatrix X = form a.Q x := by
  obtain ⟨X,hX,hx⟩ := ball_complete a h hm.1.1 (nearest_bound a.orth hm.1)
  refine ⟨X,mem_filter.mpr ⟨mem_filter.mpr ⟨hX,mt (zero_iff a.orth hx).mp hm.2.1,?_⟩,?_⟩,hx⟩
  · intro Y hY hn he
    obtain ⟨y,hy,hyl,_⟩ := ball_sound a hY
    exact (compare_iff a.orth hx hy).mpr (hm.2.2 y hyl
      (mt (zero_iff a.orth hy).mpr hn) (mt (same_iff a.orth hx hy).mpr he))
  · rw [← Rat.cast_inj (α := ℝ),mark_cast hx,size_eq a.orth hx]
    exact hm.1.2

end
end A57.Compute
