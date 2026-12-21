import A57.Triple.Levels

/-!
# Two proportional levels determine a whole column of squares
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

theorem slopes {a b : D.L} (hne : a ≠ b) {q : ℝ}
    (ha : D.amp i a ^ 2 = q * D.amp j a ^ 2)
    (hb : D.amp i b ^ 2 = q * D.amp j b ^ 2) : slope D.code i = q * slope D.code j := by
  have ht : (levels D.h (pick D.h a):ℝ) ≠ levels D.h (pick D.h b) := by
    intro he
    apply hne
    rw [← picked D.h a,← picked D.h b]
    apply Subtype.ext
    change levels D.h (pick D.h a) = levels D.h (pick D.h b)
    exact_mod_cast he
  apply mul_left_cancel₀ (sub_ne_zero.mpr ht)
  unfold amp Q at ha hb
  linear_combination ha - hb - change_level D.h i (pick D.h a) (pick D.h b) +
    q * change_level D.h j (pick D.h a) (pick D.h b)

theorem ratio_one {a b : D.L} (hne : a ≠ b) {q : ℝ}
    (ha : D.amp i a ^ 2 = q * D.amp j a ^ 2)
    (hb : D.amp i b ^ 2 = q * D.amp j b ^ 2) :
    q = 1 ∧ ∀ t : D.L, D.amp i t ^ 2 = D.amp j t ^ 2 := by
  have hs := D.slopes hne ha hb
  have he (u : V) : D.code.frame u i ^ 2 = q * D.code.frame u j ^ 2 := by
    have hi := change_level D.h i u (pick D.h a)
    rw [hs] at hi
    unfold amp Q at ha
    linear_combination hi + ha - q * change_level D.h j u (pick D.h a)
  have ht := sum_congr (s₁ := univ) rfl fun u _ => he u
  rw [normalized,← Finset.mul_sum,normalized,mul_one] at ht
  exact ⟨ht.symm,fun l => by simpa only [amp,Q,ht.symm,one_mul] using he (pick D.h l)⟩

theorem profile_at {a : D.L} {x : ℝ} (hi : D.amp i a ^ 2 = x) (hj : D.amp j a ^ 2 = x)
    (hx : (Fintype.card V:ℝ) * x ≠ 1) (t : D.L) : D.amp i t ^ 2 = D.amp j t ^ 2 := by
  have hc (u v : V) :
      (D.Q u i ^ 2-x) * (D.Q v j ^ 2-x) = (D.Q u j ^ 2-x) * (D.Q v i ^ 2-x) := by
    have h1 := change_level D.h i u (pick D.h a)
    have h2 := change_level D.h j v (pick D.h a)
    have h3 := change_level D.h j u (pick D.h a)
    have h4 := change_level D.h i v (pick D.h a)
    unfold Q
    unfold amp Q at hi hj
    rw [hi] at h1 h4
    rw [hj] at h2 h3
    rw [h1,h2,h3,h4]
    ring
  have ht := sum_congr (s₁ := univ) rfl fun v _ => hc (pick D.h t) v
  simp only [← Finset.mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,Q,normalized] at ht
  have he := mul_right_cancel₀ (sub_ne_zero.mpr hx.symm) ht
  unfold amp Q
  linarith

end Frame

end A57.Triple
end
