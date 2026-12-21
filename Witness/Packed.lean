import Witness.Fast
import Witness.Words
import Mathlib.Tactic.Linarith

/-!
# A fast exact transform, with a digit-by-digit proof

An input mask consists of one bit per point. At level n the output has
2^n digits in radix 2^17, each biased by 2^n. Both butterfly operations
fit in the digits for n ≤ 15. This permits a single integer addition to
compute all sums at one node of the tree.
-/
set_option autoImplicit false
namespace A57.Witness
open Word
variable {n : ℕ}

theorem base_succ (m : ℕ) : base (m+1) = base m * base m := by
  simp only [base,Nat.shiftLeft_eq,one_mul,pow_succ,← pow_add]
  congr 1
  ring

theorem radix_pos (m : ℕ) : 0 < base m := by
  rw [base,Nat.shiftLeft_eq,one_mul]
  exact pow_pos (by decide) _

def binary : {n : ℕ} → ℕ → Word n → ℤ
  | _, u, .nil => ↑(u%2)
  | m+1, u, .bit false x => binary (u % (1 <<< (2^m))) x
  | m+1, u, .bit true x => binary (u / (1 <<< (2^m))) x

theorem bit_value (u : ℕ) (x : Word n) : binary u x = 0 ∨ binary u x = 1 := by
  induction x generalizing u with
  | nil => rw [binary]; omega
  | bit b x ih => cases b <;> rw [binary] <;> apply ih

def pack : {n : ℕ} → (Word n → ℤ) → ℤ
  | 0, f => f .nil
  | m+1, f =>
      pack (fun x => f (.bit false x)) + pack (fun x => f (.bit true x)) * base m

theorem pack_add (f g : Word n → ℤ) :
    pack (fun x => f x + g x) = pack f + pack g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pack]
    rw [ih (fun x => f (.bit false x)) (fun x => g (.bit false x)),
        ih (fun x => f (.bit true x)) (fun x => g (.bit true x))]
    ring

theorem pack_sub (f g : Word n → ℤ) :
    pack (fun x => f x - g x) = pack f - pack g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pack]
    rw [ih (fun x => f (.bit false x)) (fun x => g (.bit false x)),
        ih (fun x => f (.bit true x)) (fun x => g (.bit true x))]
    ring

theorem pack_const (m : ℕ) (z : ℤ) :
    pack (fun _ : Word m => z) = z * ones m := by
  induction m with
  | zero => simp [pack,ones]
  | succ m ih => rw [pack,ih,ones]; push_cast; ring

def InRange (f : Word n → ℤ) := ∀ x, 0 ≤ f x ∧ f x < 131072

theorem InRange.branch {f : Word (n+1) → ℤ} (h : InRange f) (b : Bool) :
    InRange (fun x => f (.bit b x)) := fun x => h (.bit b x)

theorem pack_bounds {f : Word n → ℤ} (h : InRange f) :
    0 ≤ pack f ∧ pack f < (base n : ℤ) := by
  induction n with
  | zero => exact h .nil
  | succ n ih =>
    obtain ⟨ha,ha'⟩ := ih (h.branch false)
    obtain ⟨hb,hb'⟩ := ih (h.branch true)
    rw [pack,base_succ,Nat.cast_mul]
    have hc : (0:ℤ) ≤ base n := Int.natCast_nonneg _
    constructor
    · exact add_nonneg ha (mul_nonneg hb hc)
    · have hp := mul_le_mul_of_nonneg_right (show pack (fun x => f (.bit true x)) + 1 ≤
          (base n : ℤ) by omega) hc
      linarith

def digits (u : ℕ) (x : Word n) : ℤ := 2^n + fourier (binary u) x

theorem digits_bounds (u : ℕ) (x : Word n) : 0 ≤ digits u x ∧ digits u x ≤ 2^(n+1) := by
  induction x generalizing u with
  | nil =>
    simp only [digits,fourier,Word.sum_zero,char,binary,pow_zero,one_mul]
    omega
  | @bit m b x ih =>
    have hl := ih (u % (1 <<< (2^m)))
    have hr := ih (u / (1 <<< (2^m)))
    unfold digits at *
    rw [Word.split]
    cases b <;> simp only [binary,sign,Bool.false_and,Bool.true_and,
      Bool.false_eq_true,↓reduceIte,one_mul,neg_mul,pow_succ] at * <;>
      constructor <;> linarith

theorem digits_range (u : ℕ) (hn : n ≤ 15) : InRange (digits (n := n) u) := by
  intro x
  have h := digits_bounds u x
  refine ⟨h.1,lt_of_le_of_lt h.2 ?_⟩
  exact lt_of_le_of_lt (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2)
    (show n+1 ≤ 16 by omega)) (by decide)

theorem fft_correct (u : ℕ) (hn : n ≤ 15) :
    (fft n u : ℤ) = pack (n := n) (digits u) := by
  induction n generalizing u with
  | zero => simp [fft,pack,digits,fourier,Word.sum_zero,char,binary]
  | succ m ih =>
    let v := u % (1 <<< (2^m))
    let w := u / (1 <<< (2^m))
    have plus : (fun x : Word m => digits u (.bit false x)) =
        (fun x => digits v x + digits w x) := by
      funext x
      simp [digits,Word.split,sign,binary,v,w,pow_succ]
      ring
    have minus : (fun x : Word m => digits u (.bit true x)) =
        (fun x => digits v x + 2^(m+1) - digits w x) := by
      funext x
      simp [digits,Word.split,sign,binary,v,w,pow_succ]
      ring
    have hp := (pack_bounds ((digits_range u hn).branch true)).1
    rw [minus,pack_sub,pack_add,pack_const] at hp
    have h := ih v (by omega)
    have k := ih w (by omega)
    rw [pack,plus,minus,pack_sub,pack_add,pack_add,pack_const]
    change ((fft m v + fft m w + (fft m v + 2^(m+1) * ones m - fft m w) * base m : ℕ) : ℤ) = _
    have hle : fft m w ≤ fft m v + 2^(m+1) * ones m := by
      rw [← k,← h] at hp
      exact_mod_cast sub_nonneg.mp hp
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hle]
    push_cast
    rw [h,k]

end A57.Witness
