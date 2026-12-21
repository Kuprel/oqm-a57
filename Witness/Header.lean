import Witness.Regions

/-!
# Small headers for the two-copy construction

The first two bits of z separate the regions sharing a header. One
label uses its own header and needs no fixed bits before the address.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset
namespace Double
variable {r c : ℕ}

structure Design (r c : ℕ) where
  length : 23 ≤ r
  long : 2 ≤ c
  short : c ≤ 3

abbrev Label (c : ℕ) := Option (Fin (c+2+1))
abbrev Digit (c : ℕ) := Fin (c+2)

def twoBits (b d : Bool) : Aux := bit b (bit d nil)

def face (c : ℕ) (b : Bool) := leading c (twoBits (!b) b)

def anchor (c : ℕ) := leading c (twoBits true true)

def offset (i : Fin (c+2+1)) : Word (c+2) := Fin.cases (zero _) axis i

@[simp] theorem offset_zero : offset (0 : Fin (c+2+1)) = zero _ := by
  rw [offset,Fin.cases_zero]

@[simp] theorem offset_succ (i : Fin (c+2)) : offset i.succ = axis i := by
  rw [offset,Fin.cases_succ]

def header : Label c → Word c
  | none => anchor c
  | some i => Word.add (anchor c) (parts c 2 (offset i)).2

def key : Label c → Aux
  | none => twoBits false false
  | some i => if i.val = 0 ∨ i.val = 4 then twoBits true false
    else if i.val = 1 then twoBits false true
    else if i.val = 2 then twoBits true true else twoBits false false

def margin (l : Label c) : ℕ := if l.map Fin.val = some 5 then 0 else 2

def allows (l : Label c) (z : Aux) := margin l = 0 ∨ z = key l
instance (l : Label c) (z : Aux) : Decidable (allows l z) := by unfold allows; infer_instance

def point (i : Digit c) : Word c :=
  if h : i.val < c then axis ⟨i.val,h⟩ else face c false

def timeBit (i : Digit c) : Aux :=
  if h : i.val < c then zero _ else axis ⟨i.val-c,by omega⟩

def stamp (i : Digit c) : Aux := twoBits (decide (point i ≠ face c true)) true

def leadingBit (z : Aux) := decide (leading 1 z = bit true nil)

namespace Design
variable (B : Design r c)
include B

theorem cases_width : c = 2 ∨ c = 3 := by have := B.long; have := B.short; omega

theorem small_layout :
    (∀ b, face c b ≠ zero _) ∧
    (∀ i : Digit c, point i ≠ zero _ ∧ point i ≠ face c (leadingBit (stamp i))) ∧
    (∀ i j : Digit c, point i = point j → timeBit i = timeBit j → i = j) ∧
    (∀ l : Label c, header l ≠ zero _) ∧
    (∀ l : Label c, ∀ z, allows l z → header l ≠ face c (leadingBit z)) ∧
    (∀ l : Label c, ∀ i : Digit c, allows l (stamp i) → header l ≠ point i) ∧
    (∀ l m : Label c, ∀ z, allows l z → allows m z → header l = header m → l = m) := by
  rcases B.cases_width with rfl|rfl <;> decide +kernel

theorem main_ne (b : Bool) : face c b ≠ zero _ := B.small_layout.1 b

theorem point_ne (i : Digit c) : point i ≠ zero _ ∧
    point i ≠ face c (leadingBit (stamp i)) := B.small_layout.2.1 i

theorem point_inj {i j : Digit c} (p : point i = point j) (t : timeBit i = timeBit j) :
    i = j := B.small_layout.2.2.1 i j p t

theorem header_ne (l : Label c) : header l ≠ zero _ := B.small_layout.2.2.2.1 l

theorem outside_main (l : Label c) (z : Aux) (h : allows l z) :
    header l ≠ face c (leadingBit z) := B.small_layout.2.2.2.2.1 l z h

theorem outside_point (l : Label c) (i : Digit c) (h : allows l (stamp i)) :
    header l ≠ point i := B.small_layout.2.2.2.2.2.1 l i h

theorem label_inj {l m : Label c} {z : Aux} (hl : allows l z) (hm : allows m z)
    (h : header l = header m) : l = m := B.small_layout.2.2.2.2.2.2 l m z hl hm h

theorem first_bit (z : Word r) :
    leadingBit (leading 2 z) = decide (firstOne z = 0) := by
  rw [leadingBit,leading_twice (by decide : 1 ≤ 2),front_one (by have := B.length; omega)]
  cases decide (firstOne z = 0) <;> decide

end Design

end Double
end A57.Witness
end
