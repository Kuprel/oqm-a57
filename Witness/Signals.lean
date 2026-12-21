import Witness.Tiles
import Mathlib.Tactic.Linarith

/-!
# Two recursive signs for the quartic construction

Each step tensors a sign with the two-bit bent sign and reverses the
entry at one nonzero point. We track half its (unnormalized) transform.
The first and last steps use the alternative reversal for the second sign.
-/
set_option autoImplicit false
namespace A57.Witness
open Word Finset

namespace Signals
variable {n : ℕ}

def pm (a : Bool) : ℤ := if a then -1 else 1

@[simp] theorem pm_abs (a : Bool) : |pm a| = 1 := by cases a <;> decide
@[simp] theorem sign_abs (a b : Bool) : |sign a b| = 1 := by cases a <;> cases b <;> decide

def tensor (f : Word n → ℤ) : Word (n+2) → ℤ
  | bit a (bit b x) => sign a b * f x

theorem tensor_sum (f : Word n → ℤ) (a b : Bool) (u : Word n) :
    fourier (tensor f) (bit a (bit b u)) = 2 * sign a b * fourier f u := by
  have e (c d : Bool) :
      fourier (fun x => tensor f (bit c (bit d x))) u = sign c d * fourier f u := by
    simp only [fourier,tensor,mul_sum]
    exact sum_congr rfl fun x _ => by ring
  rw [Word.split,Word.split,Word.split,e,e,e,e]
  cases a <;> cases b <;> simp [sign] <;> ring

def reverse (f : Word n → ℤ) (a b : Bool) (x : Word (n+2)) : ℤ :=
  if x = bit a (bit b (zero n)) then -tensor f x else tensor f x

theorem reverse_sum (f : Word n → ℤ) (h0 : f (zero n) = 1) (c d a b : Bool) (u : Word n) :
    fourier (reverse f c d) (bit a (bit b u)) =
      2 * sign a b * fourier f u - 2 * (sign c d * sign a c * sign b d) := by
  let z := bit c (bit d (zero n))
  have eq : reverse f c d = fun x => tensor f x - if x = z then 2 * sign c d else 0 := by
    funext x
    by_cases h : x = z
    · subst x
      simp [reverse,z,tensor,h0]
      ring
    · simp [reverse,h,z] at *
  rw [eq]
  have ch : char u (zero n) = 1 := by rw [Word.symmetric,Word.at_zero]
  have aux : fourier (fun x => tensor f x - if x = z then 2 * sign c d else 0)
      (bit a (bit b u)) = fourier (tensor f) (bit a (bit b u)) -
        char (bit a (bit b u)) z * (2 * sign c d) := by
    simp [fourier,mul_sub,sum_sub_distrib,mul_ite]
  rw [aux,tensor_sum]
  simp only [z,char,ch]
  ring

def beta (special a b : Bool) : ℤ :=
  if special then -pm (a ^^ b) else pm b

def advance (special a b : Bool) (x y : ℤ) : ℤ × ℤ :=
  (2*sign a b*x - pm a, 2*sign a b*y - beta special a b)

structure Pair (n : ℕ) where
  S : Word n → ℤ
  T : Word n → ℤ
  val : Word n → ℤ × ℤ
  sgn : ∀ x, |S x| = 1 ∧ |T x| = 1
  origin : S (zero n) = 1 ∧ T (zero n) = 1
  sum : ∀ u, fourier S u = 2 * (val u).1 ∧ fourier T u = 2 * (val u).2

def bit0 (b : Bool) : Word 1 := bit b nil

def initial : Pair 1 where
  S _ := 1
  T | bit b nil => pm b
  val | bit false nil => (1,0)
      | bit true nil => (0,1)
  sgn x := by cases x with | bit b x => cases x; cases b <;> decide
  origin := by decide
  sum u := by
    cases u with
    | bit b u =>
      cases u
      cases b <;> simp only [fourier] <;> decide

namespace Pair
variable (P : Pair n)

def step (special : Bool) : Pair (n+2) where
  S := reverse P.S true false
  T := reverse P.T special true
  val | bit a (bit b u) => advance special a b (P.val u).1 (P.val u).2
  sgn x := by
    cases x
    rename_i a x
    cases x
    rename_i b x
    simp only [reverse]
    split_ifs <;> simp [tensor,abs_mul,(P.sgn x).1,(P.sgn x).2]
  origin := by
    simp [reverse,Word.zero,tensor,sign,P.origin]
  sum u := by
    cases u
    rename_i a u
    cases u
    rename_i b u
    rw [reverse_sum _ P.origin.1,reverse_sum _ P.origin.2,(P.sum u).1,(P.sum u).2]
    have hx : sign true false * sign a true * sign b false = pm a := by
      cases a <;> cases b <;> decide
    have hy : sign special true * sign a special * sign b true = beta special a b := by
      cases special <;> cases a <;> cases b <;> decide
    rw [hx,hy]
    simp only [advance]
    constructor <;> ring

@[simp] theorem value (s a b : Bool) (u : Word n) :
    (P.step s).val (bit a (bit b u)) = advance s a b (P.val u).1 (P.val u).2 := rfl

def Odd (P : Pair n) : Prop := ∀ u, (P.val u).1 % 2 = 1 ∧ (P.val u).2 % 2 = 1

theorem parity (s : Bool) : (P.step s).Odd := by
  intro u
  cases u
  rename_i a u
  cases u
  rename_i b u
  rw [value]
  cases s <;> cases a <;> cases b <;> simp [advance,sign,pm,beta] <;> omega

def Bound (P : Pair n) (m : ℤ) : Prop := ∀ u, |(P.val u).1| < m ∧ |(P.val u).2| < m

theorem growth {m : ℤ} (s : Bool) (h : P.Bound m) : (P.step s).Bound (m*2) := by
  intro u
  cases u
  rename_i a u
  cases u
  rename_i b u
  rw [value]
  obtain ⟨hx,hy⟩ := h u
  rw [abs_lt] at hx hy
  cases s <;> cases a <;> cases b <;> simp [advance,sign,pm,beta,abs_lt] <;> omega

end Pair

/-- One exceptional step followed by k ordinary steps. -/
def early : (k : ℕ) → Pair (1+(2+2*k))
  | 0 => initial.step true
  | k+1 => (early k).step false

theorem early_odd (k : ℕ) : (early k).Odd := by
  cases k <;> exact Pair.parity _ _

theorem early_bound (k : ℕ) : (early k).Bound (2^(k+2)) := by
  have h : initial.Bound 2 := by
    intro u
    cases u with
    | bit a u => cases u; cases a <;> decide
  induction k with
  | zero => exact initial.growth true h
  | succ k ih => rw [pow_succ]; exact (early k).growth false ih

theorem early_origin (k : ℕ) : (early k).val (zero _) = (1,1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    change ((early k).step false).val (bit false (bit false (zero _))) = _
    rw [Pair.value,ih]
    decide

end Signals
end A57.Witness
