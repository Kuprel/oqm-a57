import Witness.Primary
import Witness.Slots

/-!
# The second spectral magnitude

Once the paired words are known, a signed binary sum records all four
or five auxiliary and header bits. Its parity tests the auxiliary word.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset
namespace Double
variable {r c : ℕ}

abbrev Flags (c : ℕ) := Aux × Word c

def flags (u : Site r c) : Flags c := (u.1.2,u.2)

def testValue (s : Label c → ℤ) (u : Flags c) : ℤ :=
  s none * delta u.1 + 2 * weighted (fun j : Fin (c+2+1) =>
    s (some j) * char (join u.1 u.2) (offset j))

def partialValue (s : Label c → ℤ) (u : Flags c) : Label c → ℤ
  | none => s none * delta u.1
  | some j => 2 * 2^j.val * (s (some j) * char (join u.1 u.2) (offset j))

theorem partialSum (s : Label c → ℤ) (u : Flags c) :
    (∑ l, partialValue s u l) = testValue s u := by
  rw [Fintype.sum_option]
  simp only [partialValue,testValue,weighted,mul_sum,mul_assoc]

theorem split_offset (t : Aux) (p : Word c) (i : Fin (c+2+1)) :
    char (join t p) (offset i) =
      char t (parts c 2 (offset i)).1 * char p (parts c 2 (offset i)).2 := by
  rw [Word.symmetric,char_join,Word.symmetric t,Word.symmetric p]

namespace Design
variable (B : Design r c)

def coefficients (i : Fin r) (p : Twin r) (l : Label c) :=
  char (cut (B.split_width i l) p.2).1 (B.target i l) *
    (paired (after i) l).dual ((divide i p.1).2,(cut (B.split_width i l) p.2).2)

@[simp] theorem coeff_abs (i : Fin r) (p : Twin r) (l : Label c) :
    |B.coefficients i p l| = 1 := by simp [coefficients,abs_mul,Bend.sign]

def secondaryValue (i : Fin r) (u : Site r c) :=
  testValue (B.coefficients i u.1.1) (flags u)

theorem W_auxiliaryTerm (u : Site r c) (i : Fin r) (l : Label c) :
    W (B.auxiliaryTerm i l) u =
      if firstOne u.1.1.1 = i.val then
        2^(scaleIndex i) * 2^(base (after i)) * (char u.2 (anchor c) * auxSign.dual u.1.2) *
          partialValue (B.coefficients i u.1.1) (flags u) l
      else 0 := by
  unfold auxiliaryTerm
  rw [W_prod,W_wrap,W_secondaryMask,W_pulse,phase_word]
  split
  · cases l <;> simp only [partialValue,split_offset,coefficients,frame,Equiv.coe_fn_mk,
      divide,scaleIndex,pow_add,flags,multiplier,header,multiplicative] <;> ring
  · rw [zero_mul]

theorem W_secondary (u : Site r c) (i : Fin r) (hi : firstOne u.1.1.1 = i.val) :
    |W B.secondary u| =
      2^(scaleIndex i) * 2^(base (after i)) * |B.secondaryValue i u| := by
  unfold secondary
  rw [W_sum (fun p : Fin r × Label c => B.auxiliaryTerm p.1 p.2),
    Fintype.sum_prod_type,sum_eq_single_of_mem i (mem_univ i)]
  · simp only [W_auxiliaryTerm,hi,if_pos,← mul_sum,partialSum,abs_mul,abs_pow,
      abs_of_pos (show (0:ℤ) < 2 by decide),char_abs,auxSign.sign,mul_one]
    rfl
  · intro j _ hj
    apply sum_eq_zero
    intro l _
    rw [W_auxiliaryTerm,if_neg]
    exact fun h => hj (Fin.ext (h.symm.trans hi))

theorem W_secondary_zero (u : Site r c) (hu : u.1.1.1 = zero _) :
    W B.secondary u = 0 := by
  unfold secondary
  rw [W_sum (fun p : Fin r × Label c => B.auxiliaryTerm p.1 p.2)]
  apply sum_eq_zero
  intro p _
  rw [W_auxiliaryTerm,if_neg]
  rw [(first_eq _).mpr hu]
  exact p.1.isLt.ne'

end Design

end Double
end A57.Witness
end
