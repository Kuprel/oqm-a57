import Witness.Header

/-!
# The first sign and the extra cell

The correction at the zero pair makes the transform odd. The unused
word z = 0 belongs to the last position, where the suffix is empty.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset
namespace Double
variable {r c : ℕ}

variable {a : ℕ}

def signal (x : Region a a) : ℤ :=
  crossed x.1 * auxSign.f x.2 +
    (if a = 0 then 0 else 1) * (pulse (zero a,zero a) x.1 * (1 - auxSign.f x.2))

def number (x : Twin a) (v : Aux) (s : ℤ) : ℤ :=
  if a = 0 then 1 + 2*s*delta v else 2^a * dot x - 4*score x.2 x.1 - 1 + 2*delta v

theorem signal_abs (x : Region a a) : |signal x| = 1 := by
  have hs : |crossed x.1| = 1 := modify_abs _
  by_cases h0 : a = 0
  · simp [signal,h0,abs_mul,hs,auxSign.unit]
  by_cases h : x.1 = (zero a,zero a)
  · simp [signal,h,h0,pulse]
  · simp [signal,pulse,h,abs_mul,hs,auxSign.unit]

theorem W_signal (u : Region a a) :
    W signal u = 2 * auxSign.dual u.2 * number u.1 u.2 0 := by
  rcases u with ⟨⟨x,z⟩,t⟩
  unfold signal
  rw [W_add,W_smul,W_prod crossed auxSign.f,
    W_prod (pulse (zero a,zero a)) (fun w => 1-auxSign.f w),W_sub,W_aux,W_pulse]
  simp only [W_crossed,phase_prod,phase_word,char_end,auxSign.transform,number,dot]
  split
  · subst a
    cases x
    cases z
    simp [score,char]
  · linear_combination -4 * aux_delta t

theorem W_terminal (ha : a = 0) (u : Region a a) :
    W (fun _ => 1) u = 4 * delta u.2 := by
  subst a
  have h : W (fun _ => (1 : ℤ)) u.1 = 1 := by
    rcases u with ⟨⟨x,z⟩,t⟩
    cases x
    cases z
    rw [W_one]
    rfl
  have e := W_prod (fun _ : Twin 0 => (1:ℤ)) (fun _ : Aux => (1:ℤ)) u
  simpa only [one_mul,h,W_aux] using e

def primaryTerm (i : Fin r) (x : Core r) :=
  wrap i (split_eq i) (lastUnit i) signal x +
    (if after i = 0 then 1 else 0) * wrap i (split_eq i) (zero _) (fun _ => 1) x

def primaryPhase (i : Fin r) (z : Word r) :=
  char (divide i z).1 (lastUnit i)

def primaryValue (i : Fin r) (u : Core r) :=
  number ((divide i u.1.1).2,(divide i u.1.2).2) u.2 (primaryPhase i u.1.2)

abbrev scaleIndex (i : Fin r) := i.val+1+1

theorem W_primaryTerm (i : Fin r) (u : Core r) :
    W (primaryTerm i) u =
    if firstOne u.1.1 = i.val then
      2^(scaleIndex i) * (primaryPhase i u.1.2 * auxSign.dual u.2) * primaryValue i u
    else 0 := by
  unfold primaryTerm
  rw [W_add,W_smul,W_wrap,W_wrap]
  split
  · rw [W_signal,char_end,primaryValue,scaleIndex,pow_succ]
    by_cases h : after i = 0
    · rw [if_pos h,W_terminal h]
      simp only [number,h,if_true,frame,Equiv.coe_fn_mk,primaryPhase,divide]
      have e := aux_delta u.2
      have s := square (cut (split_eq i) u.1.2).1 (lastUnit i)
      simp only [← sq] at s
      linear_combination -4 * 2^(i.val+1) * (auxSign.dual u.2 * delta u.2 * s + e)
    · simp only [if_neg h,number,frame,Equiv.coe_fn_mk,primaryPhase,divide]
      ring
  · simp

theorem cut_empty (i : Fin r) (h : after i = 0) (z : Word r) :
    (divide i z).1 = zero _ ↔ z = zero _ := by
  have hz : ∀ n, n = 0 → ∀ x : Word n, x = zero _ := by
    rintro _ rfl x
    cases x
    rfl
  constructor
  · intro he
    apply (divide i).injective
    rw [divide,cut_zero]
    exact Prod.ext he (hz _ h _)
  · rintro rfl
    simp [divide]

namespace Design
variable (B : Design r c)

def selected (z : Word r) : Fin r :=
  ⟨min (firstOne z) (r-1),by have := B.length; omega⟩

theorem primary_abs (i : Fin r) (x : Core r) :
    |primaryTerm i x| = pulse (B.selected x.1.2) i := by
  let z := x.1.2
  have hw : |wrap i (split_eq i) (lastUnit i) signal x| =
      if firstOne z = i.val then (1:ℤ) else 0 := by
    rw [wrap_abs _ _ _ signal_abs]
    simp only [at_first z i]
    rfl
  unfold primaryTerm
  have hp : i = B.selected z ↔ i.val = min (firstOne z) (r-1) := Fin.ext_iff
  by_cases h : after i = 0
  · have h0 : |wrap i (split_eq i) (zero _) (fun _ => 1) x| =
        if firstOne z = r then (1:ℤ) else 0 := by
      rw [wrap_abs _ _ _ (fun _ => by simp)]
      simp only [first_eq,← cut_empty i h]
      rfl
    rw [if_pos h,one_mul]
    unfold after at h
    have := first_le z
    change _ = if i = B.selected z then (1:ℤ) else 0
    simp only [hp]
    split at hw <;> split at h0 <;> split <;> try omega
    all_goals first
      | rw [abs_eq_zero.mp h0,add_zero,hw]
      | rw [abs_eq_zero.mp hw,zero_add,h0]
  · rw [if_neg h,zero_mul,add_zero,hw]
    change _ = if i = B.selected z then (1:ℤ) else 0
    simp only [hp]
    unfold after at h
    split <;> split <;> omega

def primary (x : Site r c) :=
  ∑ i : Fin r, primaryTerm i x.1 * pulse (face c (decide (i.val = 0))) x.2

include B in
theorem main_abs (x : Site r c) :
    |primary x| = pulse (face c (leadingBit (leading 2 x.1.1.2))) x.2 := by
  rw [primary,sum_eq_single_of_mem (B.selected x.1.1.2) (mem_univ _)]
  · have h : (B.selected x.1.1.2).val = 0 ↔ firstOne x.1.1.2 = 0 := by
      have := B.length
      simp only [selected]
      omega
    rw [abs_mul,B.primary_abs,B.first_bit]
    simp only [h,pulse,if_true,one_mul]
    split <;> simp
  · intro i _ hi
    have h : primaryTerm i x.1 = 0 := by
      rw [← abs_eq_zero,B.primary_abs]
      exact if_neg hi
    rw [h,zero_mul]

theorem W_primary (u : Site r c) (i : Fin r) (hi : firstOne u.1.1.1 = i.val) :
    |W primary u| = 2^(scaleIndex i) * |primaryValue i u.1| := by
  unfold primary
  rw [W_sum (fun (j : Fin r) (x : Site r c) => primaryTerm j x.1 *
    pulse (face c (decide (j.val = 0))) x.2),sum_eq_single_of_mem i (mem_univ _)]
  · rw [W_prod,W_primaryTerm,if_pos hi,W_pulse]
    simp only [abs_mul,abs_pow,abs_of_pos (show (0:ℤ) < 2 by decide),primaryPhase,char_abs,
      auxSign.sign,phase_abs,mul_one]
  · intro l _ hl
    rw [W_prod,W_primaryTerm,if_neg,zero_mul]
    exact fun he => hl (Fin.ext (he.symm.trans hi))

theorem W_primary_zero (u : Site r c) (hu : u.1.1.1 = zero _) : W primary u = 0 := by
  unfold primary
  rw [W_sum (fun (j : Fin r) (x : Site r c) => primaryTerm j x.1 *
    pulse (face c (decide (j.val = 0))) x.2)]
  apply sum_eq_zero
  intro i _
  rw [W_prod,W_primaryTerm,if_neg,zero_mul]
  rw [(first_eq _).mpr hu]
  exact i.isLt.ne'

end Design

end Double
end A57.Witness
end
