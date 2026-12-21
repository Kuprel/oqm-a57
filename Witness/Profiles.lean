import Witness.Block
import Mathlib.Tactic.IntervalCases

/-! One affine parameter for every squared row, independent of frequency. -/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
attribute [local simp] at_two at_three
open SpectralMixing Matrix Finset

def level : Part → ℝ := ![0,1,3/4,1/4]

theorem levels : Function.Injective level := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [level]

namespace Block
variable (B : Block)

theorem relation (h : B.Valid) :
    (B.b:ℝ)^2 - (B.c:ℝ)^2 = 3*((B.a:ℝ)^2 - (B.d:ℝ)^2) := by
  exact_mod_cast h.profile

theorem different (h : B.Valid) : (B.matrix ^ 2) 0 0 ≠ (B.matrix ^ 2) 1 1 := by
  intro he
  have hr := B.relation h
  have hd : (B.a:ℝ)^2 ≠ (B.d:ℝ)^2 := by exact_mod_cast h.nonzero
  norm_num [sq,Matrix.mul_apply,Fin.sum_univ_succ,matrix] at he
  apply hd
  linarith

theorem second (h : B.Valid) (v : Part) :
    (B.matrix ^ 2) v v =
      (1-level v)*(B.matrix ^ 2) 0 0 + level v*(B.matrix ^ 2) 1 1 := by
  have hr := B.relation h
  fin_cases v <;> norm_num [sq,Matrix.mul_apply,Fin.sum_univ_succ,matrix,level] <;> linarith

set_option maxHeartbeats 1200000 in
theorem third (v : Part) :
    (B.matrix ^ 3) v v = 3*(B.e:ℝ)*(B.matrix ^ 2) v v - 2*(B.e:ℝ)^3 := by
  rw [show B.matrix ^ 3 = B.matrix^2 * B.matrix from pow_succ _ _]
  fin_cases v <;> norm_num [sq,Matrix.mul_apply,Fin.sum_univ_succ,matrix] <;> ring

theorem diagonal_line (h : B.Valid) (v : Part) (k : Fin (Fintype.card Part)) :
    returns B.matrix v k =
      (1-level v)*returns B.matrix 0 k + level v*returns B.matrix 1 k := by
  have hk : k.val < 4 := by simpa [Part] using k.isLt
  have diag (i : Part) : B.matrix i i = B.e := by fin_cases i <;> rfl
  unfold returns
  interval_cases k.val
  · simp
  · rw [pow_one,diag,diag,diag]
    ring
  · exact B.second h v
  · rw [B.third v,B.third 0,B.third 1,B.second h v]
    ring

theorem profile (h : B.Valid) (v i : Part) :
    B.mode.Q v i ^ 2 = (1-level v)*B.mode.Q 0 i ^ 2 + level v*B.mode.Q 1 i ^ 2 := by
  have eq := (B.mode.moment_line (B.simple h) v 0 1 (level v)).mp
    (B.diagonal_line h v) (i,i)
  simpa [Matrix.row,Modes.feature,sq] using eq

theorem changes (h : B.Valid) : ∃ i, B.mode.Q 0 i ^ 2 ≠ B.mode.Q 1 i ^ 2 := by
  by_contra! he
  apply B.different h
  rw [B.mode.power_entry, B.mode.power_entry]
  apply sum_congr rfl
  intro i _
  linear_combination (B.mode.energy i)^2 * he i

end Block
end A57.Witness
end
