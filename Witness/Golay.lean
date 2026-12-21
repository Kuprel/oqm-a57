import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing

/-!
# Disjoint complementary sequences on a cyclic group

An interval of power-of-two length can be filled with two juxtaposed
Golay sequences of half that length. Their circulant Gram matrices
sum to the interval length times the identity. The interval of length
one uses a single point mass.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness.Golay
open Matrix
variable {d a m n : ℕ} [NeZero d]

def supported (a n : ℕ) (v : ZMod d → ℝ) : Prop :=
  ∀ x, |v x| = if a ≤ x.val ∧ x.val < a+n then 1 else 0

def gram (v : ZMod d → ℝ) := circulant v * (circulant v)ᵀ

def shift (a : ℕ) (v : ZMod d → ℝ) (x : ZMod d) := v (x-a)

theorem shift_gram (a : ℕ) (v : ZMod d → ℝ) : gram (shift a v) = gram v := by
  ext i j
  simp only [gram,mul_apply,transpose_apply,circulant_apply,shift]
  refine Fintype.sum_equiv (Equiv.addRight (a : ZMod d)) _ _ ?_
  intro x
  simp [sub_add_eq_sub_sub]

theorem shifted {v : ZMod d → ℝ} (h : supported 0 n v) (hn : 0 < n) (ha : a+n ≤ d) :
    supported a n (shift a v) := by
  intro x
  have e : (a : ZMod d).val = a := ZMod.val_natCast_of_lt (by omega)
  rw [shift,h]
  have iff : (0 ≤ (x-a).val ∧ (x-a).val < 0+n) ↔ a ≤ x.val ∧ x.val < a+n := by
    constructor
    · intro hx
      have hsum : (x-a).val + (a : ZMod d).val < d := by omega
      have ht := ZMod.val_add_of_lt hsum
      rw [sub_add_cancel] at ht
      omega
    · intro hx
      rw [ZMod.val_sub (show (a : ZMod d).val ≤ x.val by omega)]
      omega
  simp only [iff]

theorem glue {x y : ℝ} {z : ℕ}
    (hx : |x| = if a ≤ z ∧ z < a+m then 1 else 0)
    (hy : |y| = if a+m ≤ z ∧ z < a+m+n then 1 else 0) :
    |x+y| = if a ≤ z ∧ z < a+(m+n) then 1 else 0 := by
  by_cases hz : z < a+m
  · rw [if_neg (by omega),abs_eq_zero] at hy
    rw [hy,add_zero,hx]
    split_ifs <;> first | rfl | omega
  · rw [if_neg (by omega),abs_eq_zero] at hx
    rw [hx,zero_add,hy]
    split_ifs <;> first | rfl | omega

omit [NeZero d] in
theorem concatenate {u v : ZMod d → ℝ} (hu : supported 0 n u) (hv : supported n n v) :
    supported 0 (n+n) (u+v) ∧ supported 0 (n+n) (u-v) := by
  constructor
  · intro x
    exact glue (hu x) (by simpa using hv x)
  · intro x
    rw [Pi.sub_apply,sub_eq_add_neg]
    exact glue (hu x) (by simpa using hv x)

omit [NeZero d] in
theorem impulse : supported 0 1 (Pi.single 0 1 : ZMod d → ℝ) := by
  intro x
  simp [Pi.single_apply,ZMod.val_eq_zero,abs_ite]

theorem golay (d k : ℕ) [NeZero d] (h : 2^k ≤ d) :
    ∃ u v : ZMod d → ℝ, supported 0 (2^k) u ∧ supported 0 (2^k) v ∧
      gram u + gram v = ((2:ℝ)^(k+1)) • (1 : Matrix (ZMod d) (ZMod d) ℝ) := by
  induction k with
  | zero =>
    refine ⟨_,_,impulse,impulse,?_⟩
    simp only [gram,circulant_single_one,transpose_one,one_mul,Nat.zero_add,pow_one,two_smul]
  | succ k ih =>
    rw [pow_succ] at h
    obtain ⟨u,v,hu,hv,hg⟩ := ih (by omega)
    have hs := shifted (a := 2^k) hv (by positivity) (by omega)
    obtain ⟨hp,hm⟩ := concatenate hu hs
    rw [pow_succ (2:ℕ),mul_two]
    refine ⟨_,_,hp,hm,?_⟩
    have e (x y : ZMod d → ℝ) : gram (x+y) + gram (x-y) = gram x + gram y + (gram x+gram y) := by
      simp only [gram,circulant_add,circulant_sub,transpose_add,transpose_sub]
      noncomm_ring
    rw [e,shift_gram,hg,pow_succ (2:ℝ) (k+1),mul_two,add_smul]

end A57.Witness.Golay
end
