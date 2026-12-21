import A57.Triple.Proportional

/-!
# Detecting when the columns are proportional away from one class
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

def cut (i : V) (t : D.L) : Prop :=
  ∃ c : ℝ, ∀ l : D.L, l ≠ t → D.amp (D.mate i) l = c * D.amp i l

def wedge (i : V) (a b : D.L) :=
  D.amp i a * D.amp (D.mate i) b - D.amp (D.mate i) a * D.amp i b

@[simp] theorem wedge_self (i : V) (a : D.L) : D.wedge i a a = 0 := by
  unfold wedge
  ring

theorem perp (hne : i ≠ j) : ∑ u, D.Q u i * D.Q u j = 0 := by
  have he := congrArg (fun M : Matrix V V ℝ => M i j) D.code.orthogonal
  simpa only [Q,mul_apply,transpose_apply,Matrix.one_apply,if_neg hne] using he

theorem not_multiple (hi : ¬whole (D.z i)) (c : ℝ) :
    ¬∀ t : D.L, D.amp (D.mate i) t = c * D.amp i t := by
  intro hh
  have he (u : V) : D.Q u (D.mate i) = c * D.Q u i := by
    rw [D.signed_amp (D.within i),hh,D.decode i u]; ring
  have hz := D.perp (D.mate_ne hi)
  simp only [he,mul_assoc,← sq,← Finset.mul_sum,Q,normalized,mul_one] at hz
  have hu : ∑ u, D.Q u (D.mate i) ^ 2 = 1 := normalized D.code _
  simp only [he,hz,zero_mul,zero_pow (by decide : 2 ≠ 0),sum_const_zero] at hu
  exact zero_ne_one hu

theorem proportional {a b : D.L} (ha : D.amp i a ≠ 0) (he : D.wedge i a b = 0) :
    D.amp (D.mate i) b = (D.amp (D.mate i) a / D.amp i a) * D.amp i b := by
  rw [div_mul_eq_mul_div,eq_div_iff ha,mul_comm]
  exact sub_eq_zero.mp he

theorem turn (hi : ¬whole (D.z i)) {a : D.L} (ha : D.amp i a ≠ 0) :
    ∃ b : D.L, D.wedge i a b ≠ 0 := by
  by_contra! hn
  exact D.not_multiple hi _ fun b => D.proportional ha (hn b)

theorem hidden {a t : D.L} (ha : D.amp i a = 0) (hat : a ≠ t) :
    D.cut i t := by
  obtain ⟨b,hba,hbt⟩ := D.third hat
  have he : ∃ c : ℝ, D.amp (D.mate i) b = c * D.amp i b := by
    by_cases hb : D.amp i b = 0
    · exact ⟨0,by rw [(D.amplitude i b).mpr hb,zero_mul]⟩
    exact ⟨_,(div_mul_cancel₀ _ hb).symm⟩
  obtain ⟨c,hc⟩ := he
  refine ⟨c,fun l hl => ?_⟩
  rcases D.triple hat hba.symm hbt.symm l with e|e|e
  · rw [e,(D.amplitude i a).mpr ha,ha,mul_zero]
  · exact (hl e).elim
  · rwa [e]

end Frame

end A57.Triple
end
