import A57.Spin.Carrier

/-!
# Connections within a class and across each matching
-/
set_option autoImplicit false
noncomputable section
namespace A57.Spin
open Finset Matrix
open scoped Classical

open A57.Witness A57.Witness.Word A57.Witness.Double
variable {l n m : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z]

namespace Carrier
variable (R : Carrier Z l)

def inside (p : Marker l) (x y : Z) := ∑ j, if p = axis j then R.selector j x y else 0

theorem inside_swap (p : Marker l) (x y : Z) : R.inside p x y = R.inside p y x := by
  simp only [inside,R.reverse _ x y]

theorem inside_zero (x y : Z) : R.inside (zero _) x y = 0 := by
  exact sum_eq_zero fun i _ => if_neg (axis_ne i).symm

theorem inside_binary (p : Marker l) (x y : Z) :
    R.inside p x y = 0 ∨ R.inside p x y = 1 := by
  by_cases h : ∃ j, p = axis j
  · obtain ⟨j,rfl⟩ := h
    simpa [inside,axis_inj.eq_iff] using R.binary j x y
  · push Not at h
    simp [inside,h]

theorem inside_acts : WalshActs R.basis R.inside (fun p u => (R.offset p u:ℝ)) := by
  let e := fun p : Marker l => fun u => ∑ j, if p = axis j then (R.value j u:ℝ) else 0
  have h (p : Marker l) : Acts R.basis (R.inside p) (e p) := by
    intro x u
    simp only [inside,e,sum_mul,ite_mul,zero_mul,mul_sum,mul_ite,mul_zero]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    by_cases he : p = axis j
    · simpa [he] using R.action j x u
    · simp [he]
  have he (p : Marker l) (u : Z) :
      (∑ z, (char p z : ℝ) * e z u) = (R.offset p u : ℝ) := by
    simp only [e,mul_sum,mul_ite,mul_zero,offset,Int.cast_sum,Int.cast_mul]
    rw [sum_comm]
    simp
  have ht := translate_action _ R.inside _ h
  simp_rw [he] at ht
  exact ht

variable (P : Paired l)

def combine (x : ℤ) (s : ℤ) (z : ℝ) :=
  ((|x|:ℤ) + (s:ℝ)*x*z) / 2

theorem combine_binary {x s : ℤ} {z : ℝ} (hx : |x|=0 ∨ |x|=1)
    (hs : |s|=1) (hz : z=1 ∨ z= -1) : combine x s z = 0 ∨ combine x s z = 1 := by
  rcases hx with e|e
  · simp [combine,abs_eq_zero.mp e]
  rcases unit_cases e with h|h <;> rcases unit_cases hs with h'|h' <;>
    rcases hz with e|e <;> norm_num [combine,h,h',e]

def joinAt (i : Dir l) (b : Bool) (s : ℤ) (p : Marker l) (x y : Z) :=
  let q := (pair (2*pairs l)).symm p
  if q.1 then ((reserve i b).raw q.2 : ℝ) else combine (P.mask i b q.2) s (R.signal i x y)

theorem join_binary (i : Dir l) (b : Bool) (s : ℤ) (hs : |s|=1)
    (p : Marker l) (x y : Z) : R.joinAt P i b s p x y = 0 ∨ R.joinAt P i b s p x y = 1 := by
  simp only [joinAt]
  split
  · rcases (reserve i b).bit ((pair (2*pairs l)).symm p).2 with h|h <;> simp [h]
  · exact combine_binary (P.bit _ _ _) hs (R.signs _ _ _)

def totalAt (u : Z) : ℝ := if u = R.base then 2*(R.halfSize:ℝ) else 0

def localValue (i : Dir l) (b : Bool) (s : ℤ) (p : Marker l) (u : Z) :=
  let q := (pair (2*pairs l)).symm p
  if q.1 then ((reserve i b).raw q.2 : ℝ) * R.totalAt u
    else ((|P.mask i b q.2|:ℤ) * R.totalAt u + (s:ℝ)*P.mask i b q.2 * R.response i u) / 2

theorem join_action (i : Dir l) (b : Bool) (s : ℤ) (p : Marker l) :
    Acts R.basis (R.joinAt P i b s p) (R.localValue P i b s p) := by
  intro x u
  have ht : (∑ y, R.basis.U y u) = R.basis.U x u * R.totalAt u := R.total x u
  simp only [joinAt,localValue]
  split
  · rw [← mul_sum,ht]; ring
  · simp only [combine,div_mul_eq_mul_div,add_mul,mul_assoc,← sum_div,sum_add_distrib,
      ← mul_sum,R.acts i x u,ht]
    ring

end Carrier

end A57.Spin
end
