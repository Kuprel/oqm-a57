import A57.Spin.Paired
import A57.Spin.Actual
import A57.Spin.Translate

/-!
# The label matrices needed by the construction
-/
set_option autoImplicit false
noncomputable section
namespace A57.Spin
open Finset Matrix
open scoped Classical

open A57.Witness A57.Witness.Word A57.Witness.Double
variable {l n m : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z]

structure Carrier (Z : Type) [Fintype Z] [DecidableEq Z] (l : ℕ) where
  axes : 2 ≤ l
  basis : Flat Z
  base : Z
  halfSize : ℤ
  room : (2:ℤ)^(3*markers l+2) ≤ halfSize
  ones : ∀ x y, basis.U x base = basis.U y base
  total : ∀ x u, (∑ y, basis.U y u) = basis.U x u * (if u = base then 2*(halfSize:ℝ) else 0)
  signal : Dir l → Z → Z → ℝ
  symmetric : ∀ i x y, signal i x y = signal i y x
  signs : ∀ i x y, signal i x y = 1 ∨ signal i x y = -1
  response : Dir l → Z → ℤ
  acts : ∀ i, Acts basis (signal i) (fun u => (response i u:ℝ))
  balanced : ∀ i, response i base = 0
  present : ∀ i u, u ≠ base → response i u ≠ 0
  identify : ∀ u v, (∀ i, |response i u| = |response i v|) → u = v
  other : ∃ u, u ≠ base
  selector : Fin (markers l) → Z → Z → ℝ
  reverse : ∀ j x y, selector j x y = selector j y x
  binary : ∀ j x y, selector j x y = 0 ∨ selector j x y = 1
  value : Fin (markers l) → Z → ℤ
  action : ∀ j, Acts basis (selector j) (fun u => (value j u:ℝ))
  weight : ∀ j u, ord j.val (value j u)
  bound : ∀ j u, |value j u| ≤ 2^(2*(j.val+1))

abbrev Label (Z : Type) (l : ℕ) := Marker l × Z

namespace Carrier
variable (R : Carrier Z l)

theorem positive : 0 < R.halfSize := lt_of_lt_of_le (by positivity) R.room

def offset (p : Marker l) (u : Z) : ℤ := ∑ j, char p (axis j) * R.value j u

theorem offset_unique {p q : Marker l} {u : Z} (he : R.offset p u = R.offset q u) : p = q := by
  have h := decode_signs Fin.val Fin.val_injective (fun j => R.value j u)
    (fun j => char p (axis j)) (fun j => char q (axis j)) (fun j => R.weight j u)
    (fun _ => char_abs _ _) (fun _ => char_abs _ _) he
  exact phase_axes (congrFun h)

theorem small_offset (p : Marker l) (u : Z) : 2 * |R.offset p u| < R.halfSize := by
  have h : |R.offset p u| ≤ (2:ℤ)^(3*markers l) := by
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _ : Fin (markers l), (2:ℤ)^(2*markers l) := by
        refine sum_le_sum fun j _ => ?_
        rw [abs_mul,char_abs,one_mul]
        exact (R.bound j u).trans (pow_le_pow_right₀ (by decide) (by omega))
      _ ≤ _ := by
        rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
          show 3*markers l = markers l + 2*markers l by omega,pow_add]
        exact mul_le_mul_of_nonneg_right (by
          exact_mod_cast (Nat.lt_pow_self (n := markers l) (by decide : (1:ℕ) < 2)).le)
          (by positivity)
  have hr := R.room
  rw [pow_add] at hr
  have ht : 0 < (2:ℤ)^(3*markers l) := by positivity
  linarith

end Carrier

end A57.Spin
end
