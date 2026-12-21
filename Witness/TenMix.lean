import Witness.Ten

/-!
# Composition with the ten-term complementary pair
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Matrix Finset
namespace Golay
variable {d a n m k : ℕ} [NeZero d]

abbrev Ten := Fin 10
abbrev Line (d : ℕ) := ZMod d → ℝ

def flip : Equiv.Perm Ten := Fin.revPerm

theorem lag_flip (i j : Ten) : lag (flip i) (flip j) = lag j i := by
  apply Fin.ext
  simp only [flip,Fin.revPerm_apply,Fin.val_rev,lag]
  omega

def alpha (i : Ten) := ((tenA i:ℝ) + tenB i)/2
def beta (i : Ten) := ((tenA i:ℝ) - tenB i)/2

def unitRow (c e : Ten → ℝ) := ∀ i, (|c i| = 1 ∧ e i = 0) ∨ (c i = 0 ∧ |e i| = 1)

theorem alpha_beta : unitRow alpha beta := by
  intro i
  have hs : ∀ j, (tenA j = 1 ∨ tenA j = -1) ∧ (tenB j = 1 ∨ tenB j = -1) := by
    decide +kernel
  rcases hs i with ⟨h|h,g|g⟩ <;> norm_num [alpha,beta,h,g]

theorem rotated : unitRow (fun i => -beta (flip i)) (fun i => alpha (flip i)) := by
  intro i
  rcases alpha_beta (flip i) with ⟨h,g⟩|⟨h,g⟩ <;> simp [h,g]

def blend (n : ℕ) (c e : Ten → ℝ) (u v : Line d) (x : ZMod d) :=
  ∑ i : Ten, (c i * shift (i.val*n) u x + e i * shift (i.val*n) v x)

theorem piece_sign {c e : Ten → ℝ} (hc : unitRow c e) {u v : Line d}
    (hu : supported 0 n u) (hv : supported 0 n v) (hp : 0 < n) (h : 10*n ≤ d)
    (i : Ten) (x : ZMod d) :
    |c i * shift (i.val*n) u x + e i * shift (i.val*n) v x| =
      if i.val*n ≤ x.val ∧ x.val < i.val*n+n then 1 else 0 := by
  have hn : i.val*n+n ≤ d := by
    rw [← Nat.succ_mul]
    exact (Nat.mul_le_mul_right _ i.isLt).trans h
  have h₁ := shifted (a := i.val*n) hu hp hn x
  have h₂ := shifted (a := i.val*n) hv hp hn x
  rcases hc i with ⟨h₃,h₄⟩|⟨h₃,h₄⟩ <;> simp [abs_mul,h₃,h₄,h₁,h₂]

theorem blend_support {c e : Ten → ℝ} (hc : unitRow c e) {u v : Line d}
    (hu : supported 0 n u) (hv : supported 0 n v) (hp : 0 < n) (h : 10*n ≤ d) :
    supported 0 (10*n) (blend n c e u v) := by
  intro x
  have hr := piece_sign hc hu hv hp h
  have iff (i : Ten) : i.val*n ≤ x.val ∧ x.val < i.val*n+n ↔ i.val = x.val/n := by
    rw [← Nat.succ_mul,← Nat.le_div_iff_mul_le hp,← Nat.div_lt_iff_lt_mul hp]
    omega
  unfold blend
  by_cases he : x.val < 10*n
  · let j : Ten := ⟨x.val/n,(Nat.div_lt_iff_lt_mul hp).mpr he⟩
    rw [sum_eq_single j]
    · rw [hr j x,if_pos ((iff j).mpr rfl)]
      simp [he]
    · intro i _ hi
      rw [← abs_eq_zero,hr i x,if_neg (fun h => hi (Fin.ext ((iff i).mp h)))]
    · simp
  · have hn (i : Ten) : ¬(i.val*n ≤ x.val ∧ x.val < i.val*n+n) := by
      have : 10 ≤ x.val/n := (Nat.le_div_iff_mul_le hp).mpr (by omega)
      rw [iff]
      omega
    rw [sum_eq_zero]
    · simp [he]
    intro i _
    rw [← abs_eq_zero,hr i x,if_neg (hn i)]

end Golay
end A57.Witness
end
