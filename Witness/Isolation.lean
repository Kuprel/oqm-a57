import Witness.Quadratics
import Mathlib.Data.Rat.Lemmas

/-!
# A common root forces the same frequency

We use twice the root as the real variable. At a nonsquare discriminant,
subtracting the two equations recovers the trace. On the exceptional
frequencies either root recovers the trace modulo the required power of two.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset
namespace Double

theorem quadratic_unique {s t p q : ℤ} {z : ℝ} (hp : ¬IsSquare p)
    (a : (z - s)^2 = p) (b : (z - t)^2 = q) : s = t ∧ p = q := by
  by_cases e : s = t
  · subst s
    exact ⟨rfl,by exact_mod_cast (a.symm.trans b)⟩
  have he : (s:ℝ) - t ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast e)
  let v : ℚ := ((q:ℚ)-p-((s:ℚ)-t)^2) / (2*((s:ℚ)-t))
  have hv : (v:ℝ) = z-s := by
    unfold v
    push_cast
    apply (div_eq_iff (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) he)).mpr
    linear_combination a - b
  exfalso
  apply hp
  rw [← Rat.isSquare_intCast_iff]
  refine ⟨v,?_⟩
  apply Rat.cast_injective (α := ℝ)
  push_cast
  rw [hv,← sq]
  exact a.symm

namespace Design
variable {r c : ℕ} (B : Design r c)

def equation (u : Site r c) (z : ℝ) := (z - W B.total u)^2 = (B.disc u : ℝ)

theorem center_record {u : Site r c} {z : ℝ} (h : center u) (e : B.equation u z) :
    ∃ b : ℤ, (u.1.2 ≠ zero _ → b = 0) ∧ z = ↑(B.recorded u + modulus r * 16 * b) := by
  unfold equation at e
  rw [B.center_disc u h,Int.cast_pow] at e
  obtain ⟨b,hb,he⟩ := B.center_trace u h
  obtain ⟨k,hk⟩ := (B.cover_valid u).1
  have h0 (hu : u.1.2 ≠ zero _) : k = 0 := by
    have hv := B.cover_zero u (Or.inr hu)
    rw [hv,eq_comm,mul_eq_zero] at hk
    exact hk.resolve_left (by unfold modulus; positivity)
  rw [B.W_total,he,hk] at e
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with hh|hh
  · refine ⟨b+k,fun hn => by rw [hb hn,h0 hn,add_zero],?_⟩
    rw [show (16:ℤ) = 8+8 by decide] at hh ⊢
    push_cast at hh ⊢
    linear_combination hh
  · refine ⟨b,hb,?_⟩
    push_cast at hh ⊢
    linear_combination hh

theorem off_center {u v : Site r c} {z : ℝ} (h : ¬center u)
    (e : B.equation u z) (f : B.equation v z) : u = v := by
  obtain ⟨ht,hd⟩ := quadratic_unique (B.nonsquare u h) e f
  have hv : ¬center v := by
    intro hc
    apply B.nonsquare u h
    rw [hd,B.center_disc v hc]
    exact ⟨_,sq _⟩
  exact B.track h hv hd ht

theorem isolated {u v : Site r c} {z : ℝ} (e : B.equation u z) (f : B.equation v z) :
    u = v := by
  by_cases hu : center u
  · by_cases hv : center v
    · obtain ⟨s,hs,ha⟩ := B.center_record hu e
      obtain ⟨t,ht,hb⟩ := B.center_record hv f
      apply B.recorded_rest hu hv hs ht
      exact_mod_cast ha.symm.trans hb
    · exact (B.off_center hv f e).symm
  exact B.off_center hu e f

end Design
end Double
end A57.Witness
end
