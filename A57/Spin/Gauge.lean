import A57.Spin.Directions
import A57.Spin.Circle

/-!
# Changing the two real coordinates at each corner of the cube
-/
set_option autoImplicit false
noncomputable section
namespace A57.Spin
open Finset Matrix
open scoped Classical

open scoped ComplexConjugate
variable {l : ℕ}

def bitsWith (h : Bool) (x : Bits l) : Dir l → Bool
  | none => h
  | some i => h ^^ x i

def target (h : Bool) (x : Bits l) := orbit (code l) (bitsWith h x)
def level (v : Side l) := (pm v.2 : ℝ) * (target false v.1).re

theorem target_re (h : Bool) (x : Bits l) : (target h x).re = (target false x).re := by
  cases h
  · rfl
  · have e : bitsWith true x = fun i => !(bitsWith false x i) := by
      funext i
      cases i <;> simp [bitsWith]
    rw [target,e,← orbit_conj,Complex.conj_re]
    rfl

theorem level_injective : Function.Injective (level (l := l)) := by
  intro u v he
  obtain ⟨hs,ht⟩ := sign_level (code l) (bitsWith false u.1) (bitsWith false v.1) u.2 v.2 he
  refine Prod.ext ?_ hs
  rcases ht with h|h
  · exact funext fun i => by simpa [bitsWith] using congrFun h (some i)
  · have := congrFun h none
    simp [bitsWith] at this

def uAxis (h : Bool) (i : Fin l) := unitTurn (code l (some i)) h
def start (l : ℕ) (h : Bool) := unitTurn (code l none) h * ∏ i : Fin l, uAxis h i
def adjust (h : Bool) (x : Bits l) := ∏ i, if x i then conj (uAxis h i) else 1

theorem u_norm (h : Bool) (i : Fin l) : Complex.normSq (uAxis h i) = 1 :=
  unitTurn_norm _ _

theorem start_norm (l : ℕ) (h : Bool) : Complex.normSq (start l h) = 1 := by
  simp only [start,map_mul,map_prod,unitTurn_norm,u_norm,prod_const_one,one_mul]

theorem adjust_norm (h : Bool) (x : Bits l) : Complex.normSq (adjust h x) = 1 := by
  rw [adjust,map_prod]
  apply prod_eq_one
  intro i _
  split <;> simp [u_norm]

theorem local_turn (h b : Bool) (i : Fin l) :
    (if b then conj (uAxis h i) else 1) ^ 2 * uAxis h i =
      unitTurn (code l (some i)) (h ^^ b) := by
  have hu := cancel_conj (u_norm h i)
  cases b
  · simp [uAxis]
  · simp only [if_true,Bool.xor_true,sq,mul_assoc,
      mul_comm (conj (uAxis h i)) (uAxis h i),hu,mul_one]
    exact conjugated _ _

theorem squared (h : Bool) (x : Bits l) : adjust h x ^ 2 * start l h = target h x := by
  rw [start,adjust,mul_left_comm,← prod_pow,← prod_mul_distrib,target,orbit,Fintype.prod_option]
  simp only [bitsWith,local_turn]

theorem transport (h : Bool) (x : Bits l) (i : Fin l) :
    unitTurn (code l (some i)) (h ^^ x i) * adjust h (changeBit i x) = adjust h x := by
  let f := fun (y : Bits l) j => if y j then conj (uAxis h j) else 1
  change _ * (∏ j, f (changeBit i x) j) = ∏ j, f x j
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (f x) (mem_univ i),← mul_assoc]
  congr 1
  · unfold f
    rw [changed]
    cases hx : x i
    · simpa [uAxis] using cancel_conj (u_norm h i)
    · simp [uAxis,conjugated]
  · refine prod_congr rfl fun j hj => ?_
    rw [show f (changeBit i x) j = f x j by simp [f,(mem_erase.mp hj).1]]

theorem transport_all (h : Bool) (x : Bits l) :
    unitTurn (code l none) h * conj (adjust h (negate x)) = adjust h x * start l h := by
  rw [start,adjust,adjust,mul_left_comm]
  congr 1
  rw [map_prod,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  cases hx : x i <;> simp [negate,hx,mul_comm (conj (uAxis h i)),cancel_conj (u_norm h i)]

end A57.Spin
end
