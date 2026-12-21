import Witness.Cylinders

/-!
# The discriminant at every frequency

Outside the center its valuation is odd and determines the first
nonzero bit. At the center both signs have zero Walsh transform.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset
namespace Double
variable {r c : ℕ}

def center (u : Site r c) := u.1.1.1 = zero _
def scalar (u : Site r c) := center u ∧ u.1.2 ≠ zero _

theorem W_word_one (u : Word r) : W (fun _ => 1) u =
    if u = zero r then (2:ℤ)^r else 0 := W_one _

theorem W_twin_one (u : Twin r) : W (fun _ => 1) u =
    if u = (zero r,zero r) then (2:ℤ)^(r+r) else 0 := by
  rw [W_one]
  simp only [Twin,orig_prod,orig_word]
  rfl

namespace Design
variable (B : Design r c)

def disc (u : Site r c) := W B.diff u ^ 2 + W B.cross u ^ 2

theorem center_eq (u : Site r c) (hu : center u) :
    W B.diff u = 0 ∧ W B.cross u = B.cover u := by
  rw [B.W_diff,B.W_cross,W_primary_zero _ hu,B.W_secondary_zero _ hu,sub_zero,
    add_zero,add_zero]
  exact ⟨rfl,rfl⟩

theorem scalar_eq (u : Site r c) (hu : scalar u) :
    W B.diff u = 0 ∧ W B.cross u = 0 := by
  obtain ⟨he,hc⟩ := B.center_eq _ hu.1
  exact ⟨he,hc.trans (B.cover_zero u (Or.inr hu.2))⟩

theorem center_disc (u : Site r c) (hu : center u) : B.disc u = B.cover u ^ 2 := by
  rw [disc,(B.center_eq u hu).1,(B.center_eq u hu).2]
  ring

theorem measured (u : Site r c) (hu : ¬center u) :
    B.disc u = 2 * (W primary u ^ 2 + W B.secondary u ^ 2) := by
  rw [disc,B.W_diff,B.W_cross,B.cover_zero u (Or.inl hu)]
  ring

theorem trace_active (u : Site r c) (hu : ¬center u) : W B.total u = transcript u.1 := by
  have h : u.1.1 ≠ (zero _,zero _) := fun he => hu (congrArg Prod.fst he)
  rw [B.W_total,B.W_common,W_twin_one,W_word_one,if_neg h,if_neg (show u.1.1.1 ≠ zero _ from hu),
    B.cover_zero u (Or.inl hu)]
  ring

theorem center_trace (u : Site r c) (hu : center u) :
    ∃ b : ℤ, (u.1.2 ≠ zero _ → b = 0) ∧ W B.common u = B.recorded u + modulus r * 16 * b := by
  have h : modulus r * 16 ∣ W (fun _ => 1) u.1.1 := by
    rw [W_twin_one,show modulus r * 16 = (2:ℤ)^(r+2+4) by rw [modulus,pow_add _ _ 4]; norm_num]
    split
    · exact pow_dvd_pow _ (by have := B.length; omega)
    · exact dvd_zero _
  obtain ⟨m,hm⟩ := h
  refine ⟨m*(4 * delta u.1.2),fun he => by simp [delta,he],?_⟩
  unfold center at hu
  rw [B.W_common,W_word_one,if_pos hu,hm,transcript,dot,hu,at_zero,recorded,modulus,pow_add]
  ring

theorem primary_disc (u : Site r c) (i : Fin r) (hi : firstOne u.1.1.1 = i.val) :
    B.disc u = 2^(2*scaleIndex i+1) * B.reduced i u := by
  have hne : ¬center u := fun h => i.isLt.ne (hi.symm.trans ((first_eq _).mpr h))
  rw [B.measured u hne,← sq_abs (W primary u),← sq_abs (W B.secondary u),
    W_primary _ _ hi,B.W_secondary _ _ hi,reduced,pow_succ (2:ℤ) (2*scaleIndex i),
    mul_comm 2 (scaleIndex i),pow_mul,mul_comm 2 (base _),pow_mul]
  simp only [mul_pow,sq_abs]
  ring

theorem nonsquare (u : Site r c) (hu : ¬center u) : ¬IsSquare (B.disc u) := by
  obtain ⟨i,hi⟩ := first_exists (x := u.1.1.1) hu
  rintro ⟨t,ht⟩
  rw [B.primary_disc u i hi,← sq] at ht
  exact odd_exponent (B.reduced_odd i u) (scaleIndex i) t ht.symm

theorem track {u v : Site r c} (hu : ¬center u) (hv : ¬center v)
    (e : B.disc u = B.disc v) (hs : W B.total u = W B.total v) : u = v := by
  obtain ⟨i,hi⟩ := first_exists (x := u.1.1.1) hu
  obtain ⟨j,hj⟩ := first_exists (x := v.1.1.1) hv
  rw [B.primary_disc u i hi,B.primary_disc v j hj] at e
  obtain ⟨he,hk⟩ := valuation (B.reduced_odd _ _) (B.reduced_odd _ _) e
  have hij : i = j := Fin.ext (by unfold scaleIndex at he; omega)
  subst j
  rw [B.trace_active u hu,B.trace_active v hv] at hs
  exact B.read_back hi hj hs hk

end Design

end Double
end A57.Witness
end
