import Witness.DigitPairs

/-!
# Two Walsh transforms recording signed digits

In a pair of spatial words, use the final position with at least one
nonzero bit. Multiplying the paired sign by the indicator of a one
in the first word there records the second frequency word.
-/
set_option autoImplicit false
namespace A57.Witness
open Word Finset
namespace Double
variable {n : ℕ}

abbrev Twin (n : ℕ) := Word n × Word n

def dot (x : Twin n) : ℤ := char x.1 x.2

theorem W_dot (u : Twin n) : W dot u = 2^n * dot u := by
  rw [W_pair]
  have e (x : Word n) : W (fun y => dot (x,y)) u.2 =
      if u.2 = x then (2:ℤ)^n else 0 := W_phase x u.2
  simp only [e,mul_ite]
  simp [dot,mul_comm]

def mark : {n : ℕ} → Twin n → ℤ
  | _, (nil,nil) => 0
  | _, (bit a x,bit b y) => sign a b *
      (mark (x,y) + (if a then 1 else 0) * pulse (zero _,zero _) (x,y))

theorem mark_zero (n : ℕ) : mark (zero n,zero n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [zero,mark,ih]

theorem mark_value (x : Twin n) : mark x = 0 ∨ mark x = dot x := by
  induction n with
  | zero => rcases x with ⟨x,y⟩; cases x; cases y; exact Or.inl rfl
  | succ n ih =>
    rcases x with ⟨x,y⟩
    cases x with
    | bit a x =>
      cases y with
      | bit b y =>
        by_cases h : (x,y) = (zero _,zero _)
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
          cases a <;> simp [mark,dot,pulse,char,mark_zero]
        · have e : pulse (zero n,zero n) (x,y) = 0 := if_neg h
          rcases ih (x,y) with he|he <;> simp [mark,e,he,dot,char] at *

theorem W_bits (f : Twin (n+1) → ℤ) (a b : Bool) (u v : Word n) :
    W f (bit a u,bit b v) =
      (W (fun x : Twin n => f (bit false x.1,bit false x.2)) (u,v) +
       sign b true * W (fun x : Twin n => f (bit false x.1,bit true x.2)) (u,v)) +
      sign a true * (W (fun x : Twin n => f (bit true x.1,bit false x.2)) (u,v) +
       sign b true * W (fun x : Twin n => f (bit true x.1,bit true x.2)) (u,v)) := by
  rw [W_pair]
  simp only [W_pair (X := Word n) (Y := Word n), phase_word,W_word]
  change fourier (fun x => fourier (fun y => f (x,y)) (bit b v)) (bit a u) = _
  rw [Word.split]
  simp only [Word.split (n := n)]
  simp only [fourier,mul_add,sum_add_distrib,mul_sum]
  simp only [mul_left_comm (char u _) (sign b true)]

theorem W_mark (u v : Word n) : W mark (u,v) = 2 * score u v := by
  induction u with
  | nil =>
    cases v
    rw [W_pair,Word.sum_zero,W_word,fourier,Word.sum_zero]
    rfl
  | bit a u ih =>
    cases v with
    | bit b v =>
      have e (c d : Bool) :
          W (fun x : Twin _ => mark (bit c x.1,bit d x.2)) (u,v) =
            sign c d * (2*score u v + (if c then 1 else 0)) := by
        simp only [mark,Prod.mk.eta,W_smul,W_add,W_pulse,phase_prod,phase_word,char_end,ih,mul_one]
      rw [W_bits,e,e,e,e]
      cases a <;> cases b <;> simp [sign,score] <;> ring

def modify (x : Twin n) := dot x - 2 * mark x

theorem modify_abs (x : Twin n) : |modify x| = 1 := by
  rcases mark_value x with h|h <;> unfold modify <;> rw [h] <;>
    rcases char_sign x.1 x.2 with e|e <;> simp [dot,e]

theorem W_modify (u v : Word n) :
    W modify (u,v) = 2^n * char u v - 4*score u v := by
  unfold modify
  rw [W_sub,W_smul,W_mark,W_dot,dot]
  dsimp
  ring

def crossed (x : Twin n) := modify (x.2,x.1)

@[simp] theorem crossed_zero (n : ℕ) : crossed (zero n,zero n) = 1 := by
  simp [crossed,modify,dot,mark_zero]

theorem W_crossed (u v : Word n) :
    W crossed (u,v) = 2^n * char u v - 4*score v u := by
  rw [W_swap]
  exact (W_modify v u).trans (by rw [Word.symmetric v])

end Double
end A57.Witness
