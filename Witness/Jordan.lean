import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A real Jordan–Wigner construction

Use one binary coordinate per sequence. On the active coordinate the
matrix has equal rows (1,-1). On each earlier coordinate it flips the
bit. The matrices anticommute, also against transposes at other sites.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness.Jordan
open Matrix
open scoped Kronecker

abbrev Mat (V : Type) := Matrix V V ℝ
variable {J V W : Type}

theorem transpose_pair (A : Mat V) (B : Mat W) : (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ := rfl

def core : Mat Bool := .of fun _ j => if j then -1 else 1
def flip : Mat Bool := .of fun i j => if i = j then 0 else 1

theorem square : core * core = 0 := by
  ext i j
  cases i <;> cases j <;> norm_num [mul_apply,Fintype.sum_bool,core]

theorem norm : core * coreᵀ + coreᵀ * core = (4:ℝ) • (1 : Mat Bool) := by
  ext i j
  cases i <;> cases j <;> norm_num [mul_apply,Fintype.sum_bool,core,one_apply]

theorem exchange : core * flip + flip * core = 0 := by
  ext i j
  cases i <;> cases j <;> norm_num [mul_apply,Fintype.sum_bool,core,flip]

theorem exchangeT : flip * coreᵀ + coreᵀ * flip = 0 := by
  ext i j
  cases i <;> cases j <;> norm_num [mul_apply,Fintype.sum_bool,core,flip]

@[simp] theorem flipT : flipᵀ = flip := by
  ext i j
  simp [flip,eq_comm]

@[simp] theorem flip2 : flip * flip = 1 := by
  ext i j
  cases i <;> cases j <;> norm_num [mul_apply,Fintype.sum_bool,flip,one_apply]

variable [Fintype V] [DecidableEq V]

structure Relations (D : J → Mat V) : Prop where
  nil : ∀ i, D i * D i = 0
  norm : ∀ i, D i * (D i)ᵀ + (D i)ᵀ * D i = (4:ℝ) • (1 : Mat V)
  pair : ∀ i j, i ≠ j → D i * D j + D j * D i = 0
  dual : ∀ i j, i ≠ j → D i * (D j)ᵀ + (D j)ᵀ * D i = 0

def step (D : J → Mat V) : Option J → Mat (Bool × V)
  | none => core ⊗ₖ (1 : Mat V)
  | some i => flip ⊗ₖ D i

theorem extend {D : J → Mat V} (h : Relations D) : Relations (step D) := by
  constructor
  · intro i
    cases i with
    | none => rw [step,← mul_kronecker_mul,square,zero_kronecker]
    | some i => rw [step,← mul_kronecker_mul,h.nil,kronecker_zero]
  · intro i
    cases i with
    | none =>
      simp only [step,transpose_pair,transpose_one,← mul_kronecker_mul,one_mul]
      rw [← add_kronecker,norm,smul_kronecker,one_kronecker_one]
    | some i =>
      simp only [step,transpose_pair,flipT,← mul_kronecker_mul,flip2]
      rw [← kronecker_add,h.norm,kronecker_smul,one_kronecker_one]
  · intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · simp only [step,← mul_kronecker_mul,one_mul,mul_one,← add_kronecker,exchange,zero_kronecker]
    · rw [add_comm]
      simp only [step,← mul_kronecker_mul,one_mul,mul_one,← add_kronecker,exchange,zero_kronecker]
    · rename_i i j
      simp only [step,← mul_kronecker_mul,flip2]
      rw [← kronecker_add,h.pair i j (fun e => hij (congrArg some e)),kronecker_zero]
  · intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · simp only [step,transpose_pair,flipT,← mul_kronecker_mul,one_mul,mul_one,← add_kronecker,
        exchange,zero_kronecker]
    · simp only [step,transpose_pair,transpose_one,← mul_kronecker_mul,one_mul,mul_one,
        ← add_kronecker,exchangeT,zero_kronecker]
    · rename_i i j
      simp only [step,transpose_pair,flipT,← mul_kronecker_mul,flip2]
      rw [← kronecker_add,h.dual i j (fun e => hij (congrArg some e)),kronecker_zero]

end A57.Witness.Jordan
end
