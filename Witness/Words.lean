import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Binary words and unnormalized Walsh transforms

The type of words is recursive to make the transform equation a theorem on
two halves of equal length. The leading digit is the most significant.
-/
set_option autoImplicit false
namespace A57.Witness
open Finset

inductive Word : ℕ → Type
  | nil : Word 0
  | bit {n : ℕ} (b : Bool) (x : Word n) : Word (n+1)
deriving DecidableEq

namespace Word
variable {n : ℕ}

def pair (n : ℕ) : (Bool × Word n) ≃ Word (n+1) where
  toFun p := bit p.1 p.2
  invFun | bit b x => (b,x)
  left_inv _ := rfl
  right_inv x := by cases x; rfl

instance instFintype : (n : ℕ) → Fintype (Word n)
  | 0 => ⟨{nil},fun x => by cases x; simp⟩
  | n+1 => by
    let _ := instFintype n
    exact Fintype.ofEquiv _ (pair n)

@[simp] theorem card (n : ℕ) : Fintype.card (Word n) = 2^n := by
  induction n with
  | zero =>
    have h : (univ : Finset (Word 0)) = {nil} := by ext x; cases x; simp
    simp [Fintype.card,h]
  | succ n ih => rw [← Fintype.card_congr (pair n),Fintype.card_prod,ih,Fintype.card_bool,pow_succ']

def zero : (n : ℕ) → Word n
  | 0 => nil
  | n+1 => bit false (zero n)

instance : Inhabited (Word n) := ⟨zero n⟩

def add : {n : ℕ} → Word n → Word n → Word n
  | _, nil, nil => nil
  | _, bit a x, bit b y => bit (a ^^ b) (add x y)

def sign (a b : Bool) : ℤ := if a && b then -1 else 1

def char : {n : ℕ} → Word n → Word n → ℤ
  | _, nil, nil => 1
  | _, bit a x, bit b y => sign a b * char x y

theorem comm (x y : Word n) : add x y = add y x := by
  induction x with
  | nil => cases y; rfl
  | bit a x ih => cases y with | bit b y => simp only [add,ih y,Bool.xor_comm a b]

@[simp] theorem cancel (x y : Word n) : add x (add x y) = y := by
  induction x with
  | nil => cases y; rfl
  | bit a x ih => cases y with | bit b y => cases a <;> cases b <;> simp [add,ih]

@[simp] theorem self (x : Word n) : add x x = zero n := by
  induction x with
  | nil => rfl
  | bit b x ih => simp [add,zero,ih]

def translate (x : Word n) : Equiv.Perm (Word n) where
  toFun := add x
  invFun := add x
  left_inv := cancel x
  right_inv := cancel x

theorem symmetric (x y : Word n) : char x y = char y x := by
  induction x with
  | nil => cases y; rfl
  | bit a x ih => cases y with | bit b y => cases a <;> cases b <;> simp [char,ih y,sign]

@[simp] theorem at_zero (x : Word n) : char (zero n) x = 1 := by
  induction x with
  | nil => rfl
  | bit b x ih => simp [zero,char,sign,ih]

@[simp] theorem square (x y : Word n) : char x y * char x y = 1 := by
  induction x with
  | nil => cases y; rfl
  | bit a x ih =>
    cases y with
    | bit b y =>
      rw [char,mul_mul_mul_comm,ih]
      cases a <;> cases b <;> decide

theorem multiplicative (x y z : Word n) : char x (add y z) = char x y * char x z := by
  induction x with
  | nil => cases y; cases z; rfl
  | bit a x ih =>
    cases y with
    | bit b y =>
      cases z with
      | bit c z =>
        rw [add,char,char,char,ih,mul_mul_mul_comm (sign a b)]
        have e : sign a (b ^^ c) = sign a b * sign a c := by cases a <;> cases b <;> cases c <;> decide
        rw [e]

theorem sum_zero {R : Type*} [AddCommMonoid R] (f : Word 0 → R) :
    ∑ x, f x = f nil := by
  have h : (univ : Finset (Word 0)) = {nil} := by ext x; cases x; simp
  rw [h,sum_singleton]

theorem halves {R : Type*} [AddCommMonoid R] (f : Word (n+1) → R) :
    ∑ x, f x = (∑ x, f (bit false x)) + ∑ x, f (bit true x) := by
  rw [← Equiv.sum_comp (pair n) f, Fintype.sum_prod_type,Fintype.sum_bool,add_comm]
  rfl

theorem orthogonal (u v : Word n) :
    ∑ x, char u x * char v x = if u = v then (2:ℤ)^n else 0 := by
  induction u with
  | nil => cases v; rw [sum_zero]; decide
  | @bit m b u ih =>
    cases v with
    | bit c v =>
      rw [halves]
      simp only [char, mul_mul_mul_comm (sign _ _) (char _ _),← mul_sum,ih]
      cases b <;> cases c <;> by_cases h : u = v <;> simp [sign,h,pow_succ] <;> ring

def fourier (f : Word n → ℤ) (u : Word n) : ℤ := ∑ x, char u x * f x

theorem split (f : Word (n+1) → ℤ) (b : Bool) (u : Word n) :
    fourier f (bit b u) =
      fourier (fun x => f (bit false x)) u +
      sign b true * fourier (fun x => f (bit true x)) u := by
  rw [fourier,fourier,fourier,halves]
  simp [char,sign,mul_sum]

end Word
end A57.Witness
