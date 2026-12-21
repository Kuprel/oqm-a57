import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.List.Dedup
import Mathlib.Data.Finset.Card

/-!
# Finite discount sums

The equal-size arithmetic extends the earlier standalone calculation in
the author's two-state notes. Here the upper bounds will be applied
directly to every spectral pair of the graph. Indices 1 and 2 use exact
discriminants. Index 3 undercharges all reduced products at least 3.
-/
set_option autoImplicit false
namespace A57.Gap
open Finset


def oddList : List ℕ := [1,3,5,7,9,11,13,15]
def diagonals : List ℤ := [-8,-6,-4,-2,0,2,4,6,8]
def couplings : List ℕ := [2,4,6,8]

def base (d : ℕ) := if d = 1 then 5 else 1
def extra (d : ℕ) := if d = 1 then 3 else 0
def maximum (d : ℕ) := if d = 1 then 1320 else 169

def loss (d P j : ℕ) := max (P-base d*j^2) (2*P-2*(base d+extra d)*j^2)
def integerLoss (d P : ℕ) := (oddList.map (loss d P)).sum

structure Tag where
  tr : ℤ
  disc : ℕ
  keep : ℕ
  deriving DecidableEq

structure Record where
  tag : Tag
  price : ℕ
  deriving DecidableEq

def price (d : ℕ) (x y : ℤ) (h : ℕ) : ℕ :=
  (base d+extra d)*((2*x+1).natAbs^2+(2*y+1).natAbs^2)+8*base d*d*h^2

def key (d : ℕ) (x y : ℤ) (h : ℕ) : Tag :=
  ⟨x+y,(x-y).natAbs^2+4*d*h^2,if d = 3 then h else 0⟩

def possible (d : ℕ) (r : Record) : Bool :=
  r.price < 2*maximum d && (d == 3 || Nat.sqrt r.tag.disc ^ 2 != r.tag.disc)

def candidates (d : ℕ) : List Record :=
  diagonals.flatMap fun x => diagonals.flatMap fun y =>
    if x > y then [] else couplings.filterMap fun h =>
      let r : Record := ⟨key d x y h,price d x y h⟩
      if possible d r then some r else none

def costs (d : ℕ) : List Record :=
  if d = 1 then
    let cs := (candidates d).eraseDups
    cs.filter fun a => !cs.any fun b => b.tag == a.tag && b.price < a.price
  else candidates d

def planeLoss (d P : ℕ) := ((costs d).map fun r => 2*P-r.price).sum

def entries (d : ℕ) (ps : List ℕ) :=
  ps.map fun p => (integerLoss d p,planeLoss d p)

set_option maxHeartbeats 5000000 in
theorem equal_table : entries 1 [160,400,900,1320] =
    [(515,80),(1995,1904),(6710,18408),(11945,51200)] := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem twice_table : entries 2 [25,64,169] =
    [(80,0),(344,166),(1456,3536)] := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem other_table : entries 3 [25,64,169] =
    [(80,0),(344,72),(1456,3312)] := by decide +kernel

end A57.Gap
