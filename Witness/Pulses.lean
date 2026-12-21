import Witness.ReadBack

/-!
# The trace at the zero and unit headers

A negative bent sign contributes two to the trace. Each pulse is
constant on the first spatial word, so only the integer blocks see it.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset
namespace Double
variable {r c : ℕ}

def home (x : Core r) :=
  (fun _ : Twin r => (1:ℤ)) x.1 * (fun _ : Aux => (1:ℤ)) x.2 -
    dot x.1 * (fun _ : Aux => (1:ℤ)) x.2 + 2 * (mark x.1 * pulse (zero _) x.2)

theorem home_binary (x : Core r) : home x = 0 ∨ home x = 2 := by
  rcases mark_value x.1 with hm|hm <;>
    rcases char_sign x.1.1 x.1.2 with h|h <;>
    simp only [home,hm,dot,h,pulse] <;> split <;> decide

theorem home_origin (r : ℕ) : home (orig (Core r)) = 0 := by
  simp [home,Core,Region,dot,mark_zero]

theorem W_home (u : Core r) : W home u =
    transcript u + W (fun _ => 1) u.1 * (4 * delta u.2) := by
  unfold home
  rw [W_add,W_sub,W_prod (fun _ : Twin r => 1) (fun _ : Aux => 1),W_smul,
    W_prod dot (fun _ : Aux => 1),W_prod mark (pulse (zero 2)),W_aux,W_pulse,
    W_dot,phase_word,char_end]
  have e : W mark u.1 = 2 * score u.1.1 u.1.2 := W_mark _ _
  rw [e,transcript,pow_add]
  ring

def rise (m : ℕ) (x : Word (2*m)) := 1 - (standard m).f x

def amplitude (m : ℕ) (u : Word (2*m)) :=
  (if u = zero _ then (2:ℤ)^m else 0) - (standard m).dual u

theorem amplitude_odd (m : ℕ) (hm : 0 < m) (u : Word (2*m)) :
    amplitude m u % 2 = 1 := by
  have h := unit_cases ((standard m).sign u)
  have hd : (2:ℤ) ∣ 2^m := dvd_pow_self _ hm.ne'
  unfold amplitude
  split <;> omega

theorem W_rise (m : ℕ) (u : Word (2*m)) : W (rise m) u = 2^m * amplitude m u := by
  unfold rise
  rw [W_sub,W_one,(standard m).transform,amplitude,orig_word]
  change (if u = zero _ then (2:ℤ)^(2*m) else 0) - _ = _
  rw [show (2:ℤ)^(2*m) = 2^m * 2^m by rw [two_mul,pow_add]]
  by_cases h : u = zero _ <;> simp only [h,if_true,if_false] <;> ring

abbrev level (i : Digit c) := i.val+2
abbrev gap (r : ℕ) (i : Digit c) := r-(2*level i+2)

def pulseKey (r : ℕ) (i : Digit c) := join (stamp i) (zero (gap r i))

def signature (x : Aux × Word c) (i : Digit c) : ℤ :=
  char x.2 (point i) * char x.1 (timeBit i)

@[simp] theorem signature_abs (x : Aux × Word c) (i : Digit c) :
    |signature x i| = 1 := by simp [signature,abs_mul]

abbrev modulus (r : ℕ) := (2:ℤ)^(r+2)

namespace Design
variable (B : Design r c)

include B in
theorem span_eq (i : Digit c) : r = 2*level i + (gap r i + 2) := by
  have := B.length
  have := B.short
  unfold gap level
  omega

def bump (i : Digit c) (z : Word r) :=
  pulse (pulseKey r i) (cut (B.span_eq i) z).1 * rise (level i) (cut (B.span_eq i) z).2

def strength (z : Word r) (i : Digit c) :=
  char (cut (B.span_eq i) z).1 (pulseKey r i) * amplitude (level i) (cut (B.span_eq i) z).2

theorem strength_odd (z : Word r) (i : Digit c) : B.strength z i % 2 = 1 := by
  unfold strength
  apply odd_mul _ (amplitude_odd _ (by unfold level; omega) _)
  rcases char_sign (cut (B.span_eq i) z).1 (pulseKey r i) with h|h <;> rw [h] <;> decide

theorem W_bump (i : Digit c) (z : Word r) :
    W (B.bump i) z = 2^(level i) * B.strength z i := by
  unfold bump
  rw [W_at,W_rise,strength,mul_left_comm]

def boost (i : Digit c) (x : Site r c) :=
  (((fun _ : Word r => (1:ℤ)) x.1.1.1 * B.bump i x.1.1.2) * pulse (timeBit i) x.1.2) *
    pulse (point i) x.2

theorem boost_binary (i : Digit c) (x : Site r c) :
    B.boost i x = 0 ∨ B.boost i x = 2 := by
  have h := unit_cases ((standard (level i)).unit (cut (B.span_eq i) x.1.1.2).2)
  rcases h with h|h <;> simp only [boost,bump,rise,h,pulse] <;>
    split_ifs <;> decide

theorem boost_location {i : Digit c} {x : Site r c} (h : B.boost i x ≠ 0) :
    x.2 = point i ∧ x.1.2 = timeBit i ∧ leading 2 x.1.1.2 = stamp i := by
  have hp : x.2 = point i := by by_contra he; simp [boost,pulse,he] at h
  have ht : x.1.2 = timeBit i := by by_contra he; simp [boost,pulse,he] at h
  have hz : (cut (B.span_eq i) x.1.1.2).1 = pulseKey r i := by
    by_contra he
    simp [boost,bump,pulse,he] at h
  refine ⟨hp,ht,?_⟩
  rw [← leading_twice (show 2 ≤ gap r i + 2 by omega) x.1.1.2,head_cut hz,
    pulseKey,leading_join]

def common (x : Site r c) :=
  home x.1 * pulse (zero c) x.2 + ∑ i, B.boost i x

theorem common_support (x : Site r c) (h : B.common x ≠ 0) :
    B.common x = 2 ∧ (x.2 = zero c ∨
      ∃ i : Digit c, x.2 = point i ∧ leading 2 x.1.1.2 = stamp i) := by
  by_cases hb : ∃ i, B.boost i x ≠ 0
  · obtain ⟨i,hi⟩ := hb
    obtain ⟨hp,ht,hz⟩ := B.boost_location hi
    refine ⟨?_,Or.inr ⟨i,hp,hz⟩⟩
    rw [common,sum_eq_single_of_mem i (mem_univ _)]
    · rw [pulse,if_neg (hp ▸ (B.point_ne i).1 : x.2 ≠ zero c),mul_zero,zero_add]
      exact (B.boost_binary i x).resolve_left hi
    · intro j _ hn
      by_contra hj
      obtain ⟨hq,hw,_⟩ := B.boost_location hj
      exact hn (B.point_inj (hq.symm.trans hp) (hw.symm.trans ht))
  · push Not at hb
    simp only [common,hb,sum_const_zero,add_zero,pulse] at h ⊢
    split at h
    · rename_i he
      rw [if_pos he,mul_one]
      exact ⟨(home_binary _).resolve_left (by simpa only [mul_one] using h),Or.inl he⟩
    · simp at h

theorem common_origin : B.common (orig _) = 0 := by
  have h (i : Digit c) : B.boost i (orig _) = 0 := by
    by_contra hn
    have e := (B.boost_location hn).1
    exact (B.point_ne i).1 (by simpa only [Site,orig_prod,orig_word] using e.symm)
  rw [common]
  have ht : (orig (Site r c)).1 = orig _ := by simp only [Site,orig_prod]
  simp only [ht,home_origin,zero_mul,h,sum_const_zero,add_zero]

def message (u : Site r c) :=
  weighted (fun i => B.strength u.1.1.2 i * signature (flags u) i)

theorem W_boost (i : Digit c) (u : Site r c) :
    W (B.boost i) u = W (fun _ => 1) u.1.1.1 * 4 *
      (2^i.val * (B.strength u.1.1.2 i * signature (flags u) i)) := by
  unfold boost
  rw [W_prod (fun x : Core r => (1 * B.bump i x.1.2) * pulse (timeBit i) x.2) (pulse (point i)),
    W_prod (fun x : Twin r => 1 * B.bump i x.2) (pulse (timeBit i)),
    W_prod (fun _ : Word r => 1) (B.bump i),W_pulse,W_pulse,W_bump,
    phase_word,phase_word,signature,flags,level,pow_add]
  ring

theorem W_common (u : Site r c) : W B.common u =
    transcript u.1 + W (fun _ => 1) u.1.1 * (4 * delta u.1.2) +
    W (fun _ => 1) u.1.1.1 * 4 * B.message u := by
  unfold common
  rw [W_add,W_prod home (pulse _),W_pulse,phase_word,char_end,mul_one,W_home,
    W_sum B.boost]
  simp only [W_boost,← mul_sum,message,weighted]

end Design

end Double
end A57.Witness
end
