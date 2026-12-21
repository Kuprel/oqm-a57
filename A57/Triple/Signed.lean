import A57.Triple.Cut

/-!
# The two supported pieces of a conjugate pair
-/
set_option autoImplicit false
noncomputable section
namespace A57.Triple
open Finset Matrix
open scoped Classical

open SpectralMixing A57.Order A57.Order.RootCode A57.Peak
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace Frame
variable (D : Frame G) {i j k : V}

variable {t : D.L}

def center (i : V) := (D.z i + D.z (D.mate i)) / 2
def radius (i : V) := (D.z i - D.z (D.mate i)) / 2

theorem center_radius (i : V) : D.center i + D.radius i = D.z i := by
  unfold center radius
  ring

theorem center_sub (i : V) : D.center i - D.radius i = D.z (D.mate i) := by
  unfold center radius
  ring

theorem center_rat (hi : ¬whole (D.z i)) : rat (D.center i) :=
  (D.trace_pair hi).div ⟨2,by norm_num⟩

theorem radius_irr (hi : ¬whole (D.z i)) : ¬rat (D.radius i) := by
  intro h
  apply D.not_rat hi
  rw [← D.center_radius i]
  exact (D.center_rat hi).add h

def inner (i : V) (t : D.L) (u : V) : ℤ := if index D.h u = t then D.sg i u else 0
def outside (i : V) (t : D.L) (u : V) : ℝ :=
  if index D.h u = t then 0 else D.Q u i / D.amp i t

theorem inner_at (i : V) (t : D.L) : D.inner i t (pick D.h t) = 1 := by
  simp [inner,sg,chosen]

theorem out_at (i : V) (t : D.L) : D.outside i t (pick D.h t) = 0 := by
  simp [outside]

theorem outside_sq (hi : ¬whole (D.z i)) (hj : ¬whole (D.z j)) (hc : D.cut i t)
    (hd : D.cut j t) (u : V) : D.outside i t u ^ 2 = D.outside j t u ^ 2 := by
  unfold outside
  split
  · rfl
  · rw [div_pow,div_pow,D.common hi hj hc hd]
    unfold amp
    rw [D.common hi hj hc hd]

theorem split_col (hi : ¬whole (D.z i)) (hc : D.cut i t) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ u : V,
      D.Q u i = D.amp i t * ((D.inner i t u:ℝ) + D.outside i t u) ∧
      D.Q u (D.mate i) = c * D.amp i t * (-(D.inner i t u:ℝ) + D.outside i t u) := by
  obtain ⟨c,hs,he⟩ := D.shape_col hi hc
  have hn : c ≠ 0 := by intro hz; rw [hz] at hs; norm_num at hs
  refine ⟨c,hn,fun u => ?_⟩
  rw [he,inner,outside]
  split
  · rename_i hu
    rw [D.decode i u,hu]
    constructor <;> ring
  · rw [Int.cast_zero]
    have hz := D.nonzero hi hc
    constructor <;> field_simp <;> ring

end Frame

end A57.Triple
end
