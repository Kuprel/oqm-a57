import A57.Spin.Signals

/-!
# The constant column and the internal selectors
-/
set_option autoImplicit false
noncomputable section
namespace A57.Spin
open Finset Matrix
open scoped Classical

open A57.Witness A57.Witness.Word A57.Witness.Double A57.Witness.Many
variable {t g l : ℕ}

namespace ArrayData
variable (A : ArrayData t g)

def halfSize : ℤ := 2^(40*g) * (A.G.volume univ:ℤ)

theorem room (h : 3*markers l+2 ≤ 40*g) : (2:ℤ)^(3*markers l+2) ≤ A.halfSize := by
  refine (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) h).trans ?_
  exact le_mul_of_one_le_right (by positivity)
    (by exact_mod_cast (show 1 ≤ A.G.volume univ from A.G.volume_pos _))

theorem other : ∃ x : A.Labels, x ≠ A.unit :=
  ⟨(bit true (zero _),A.G.unit),by simp [unit,Word.zero]⟩

def select {a : ℕ} (C : Cap (40*g+1) a) (x y : A.Labels) : ℝ :=
  if x.2 = y.2 then C.raw (add x.1 y.1) else 0

variable {a : ℕ} (C : Cap (40*g+1) a)

theorem symm_select (x y : A.Labels) : A.select C x y = A.select C y x := by
  simp only [select,Word.comm x.1,eq_comm]

theorem select_binary (x y : A.Labels) : A.select C x y = 0 ∨ A.select C x y = 1 := by
  rcases C.bit (add x.1 y.1) with h|h <;> by_cases he : x.2=y.2 <;> simp [select,he,h]

variable [NeZero t]

def flat := A.G.matrix.standard.walsh (40*g+1)

theorem constant (x y : A.Labels) : A.flat.U x A.unit = A.flat.U y A.unit := by
  have hh (z) : A.G.matrix.C z A.G.unit = 1 := A.G.matrix.ones _
  simp only [flat,Flat.walsh,unit,of_apply,Word.at_zero,Hadamard.standard,hh]

theorem all_sum (x u : A.Labels) : (∑ y, A.flat.U y u) =
    A.flat.U x u * (if u = A.unit then 2*(A.halfSize:ℝ) else 0) := by
  have hh : Acts A.G.matrix.standard (fun _ _ => 1) (fun v => (A.massAt v:ℝ)) := by
    intro a v
    simp [A.G.ones a v,massAt]
  have hh' := translate_action (n := 40*g+1) A.G.matrix.standard (fun _ _ _ => 1)
    (fun _ v => (A.massAt v:ℝ)) (fun _ => hh) x u
  have hc : (∑ z, (char u.1 z:ℝ)) = if u.1 = zero _ then (2:ℝ)^(40*g+1) else 0 := by
    have hw := Word.orthogonal u.1 (zero _)
    simp only [Word.at_zero,mul_one] at hw
    exact_mod_cast hw
  change (∑ y, (A.G.matrix.standard.walsh _).U y u) = _
  simp only [one_mul,← sum_mul,hc] at hh'
  rw [hh']
  refine congrArg ((A.flat.U x u) * ·) ?_
  have he : u=A.unit ↔ u.1=zero _ ∧ u.2=A.G.unit := Prod.ext_iff
  simp only [he]
  by_cases h : u.1 = zero _ <;> by_cases h' : u.2 = A.G.unit <;>
    simp [h,h',massAt,halfSize,pow_succ]
  ring

theorem select_action : Acts A.flat (A.select C) (fun u => (fourier C.raw u.1:ℝ)) := by
  intro x u
  simp only [fourier,Int.cast_sum,Int.cast_mul]
  refine translate_action A.G.matrix.standard
    (fun z a b => if a=b then (C.raw z:ℝ) else 0) (fun z _ => (C.raw z:ℝ)) ?_ x u
  intro z a b
  simp [mul_comm]

end ArrayData

end A57.Spin
end
