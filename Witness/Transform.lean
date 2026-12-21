import Witness.Words
import math.SpectralMixing

/-!
# Lifting modes of small matrices through a Walsh transform

The two finite index types are the binary translations and the parts.
No simplicity assumption is needed to assemble the spectral decomposition.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Matrix Finset SpectralMixing

structure Transform (n : ℕ) (I : Type) [Fintype I] [DecidableEq I] where
  raw : Word n → Matrix I I ℝ
  block : Word n → Matrix I I ℝ
  modes : ∀ u, Modes (block u)
  equation : ∀ u i j, (∑ x, (Word.char u x : ℝ) * raw x i j) = block u i j

namespace Transform
variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] (S : Transform n I)

def scale (n : ℕ) : ℝ := (Real.sqrt ((2:ℝ)^n))⁻¹

theorem scale_sq (n : ℕ) : scale n ^ 2 * (2:ℝ)^n = 1 := by
  rw [scale,inv_pow,Real.sq_sqrt (by positivity),inv_mul_cancel₀ (by positivity)]

theorem scale_ne (n : ℕ) : scale n ≠ 0 := by
  intro h
  have := scale_sq n
  simp [h] at this

def matrix : Matrix (Word n × I) (Word n × I) ℝ :=
  .of fun x y => S.raw (Word.add x.1 y.1) x.2 y.2

def Q : Matrix (Word n × I) (Word n × I) ℝ :=
  .of fun x u => scale n * (Word.char u.1 x.1 : ℝ) * (S.modes u.1).Q x.2 u.2

def energy (u : Word n × I) : ℝ := (S.modes u.1).energy u.2

theorem entry_square (x u : Word n × I) :
    S.Q x u ^ 2 = scale n ^ 2 * (S.modes u.1).Q x.2 u.2 ^ 2 := by
  have hh : (Word.char u.1 x.1 : ℝ)^2 = 1 := by
    rw [sq]; exact_mod_cast Word.square u.1 x.1
  simp only [Q,of_apply,mul_pow,hh,mul_one]

theorem inner (u v : Word n) :
    (∑ x, (Word.char u x : ℝ) * (Word.char v x : ℝ)) =
      if u = v then (2:ℝ)^n else 0 := by
  exact_mod_cast Word.orthogonal u v

theorem columns : S.Qᵀ * S.Q = 1 := by
  ext ⟨u,i⟩ ⟨v,j⟩
  rw [mul_apply,Fintype.sum_prod_type]
  have h : ∀ x, (∑ k, S.Qᵀ (u,i) (x,k) * S.Q (x,k) (v,j)) =
      ((Word.char u x : ℝ) * Word.char v x) *
      (scale n ^ 2 * ((S.modes u).Qᵀ * (S.modes v).Q) i j) := by
    intro x
    rw [mul_apply,mul_sum,mul_sum]
    exact sum_congr rfl fun k _ => by simp only [transpose_apply,Q,of_apply]; ring
  simp only [h,← sum_mul,inner]
  by_cases huv : u = v
  · subst v
    rw [if_pos rfl,(S.modes u).cols,← mul_assoc,mul_comm ((2:ℝ)^n),scale_sq,one_mul]
    simp [one_apply]
  · simp [huv,one_apply]

theorem shift (x u : Word n) (i j : I) :
    (∑ y, S.raw (Word.add x y) i j * (Word.char u y : ℝ)) =
      (Word.char u x : ℝ) * S.block u i j := by
  rw [← Equiv.sum_comp (Word.translate x) (fun y =>
    S.raw (Word.add x y) i j * (Word.char u y : ℝ)),← S.equation,mul_sum]
  apply sum_congr rfl
  intro y _
  change S.raw (Word.add x (Word.add x y)) i j * (Word.char u (Word.add x y) : ℝ) = _
  rw [Word.cancel,Word.multiplicative,Int.cast_mul]
  ring

theorem eigenspaces (u : Word n) :
    S.block u * (S.modes u).Q = (S.modes u).Q * diagonal (S.modes u).energy := by
  have he := congrArg (fun M => M * (S.modes u).Q) (S.modes u).decomp
  simpa only [Matrix.mul_assoc,(S.modes u).cols,mul_one] using he

theorem action : S.matrix * S.Q = S.Q * diagonal S.energy := by
  ext ⟨x,i⟩ ⟨u,k⟩
  rw [mul_apply,Fintype.sum_prod_type,sum_comm,mul_diagonal]
  have h : ∀ j, (∑ y, S.matrix (x,i) (y,j) * S.Q (y,j) (u,k)) =
      scale n * (Word.char u x : ℝ) * (S.block u i j * (S.modes u).Q j k) := by
    intro j
    trans scale n * (∑ y, S.raw (Word.add x y) i j * (Word.char u y : ℝ)) *
      (S.modes u).Q j k
    · rw [mul_sum,sum_mul]
      exact sum_congr rfl fun y _ => by simp only [matrix,Q,of_apply]; ring
    · rw [S.shift]; ring
  simp only [h]
  rw [← mul_sum,← Matrix.mul_apply,S.eigenspaces,Matrix.mul_diagonal]
  simp only [Q,of_apply,energy,mul_assoc]

def lift : Modes S.matrix where
  Q := S.Q
  energy := S.energy
  cols := S.columns
  rows := mul_eq_one_comm.mp S.columns
  decomp := by
    rw [← S.action,Matrix.mul_assoc,mul_eq_one_comm.mp S.columns,mul_one]

end Transform
end A57.Witness
end
