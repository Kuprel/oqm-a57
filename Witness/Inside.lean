import Witness.Bands
import Witness.Pivots

/-!
# Combining the original internal edges with the signed displacements
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset
namespace JointLift
variable {n b l t : ℕ}

open Matrix
variable {I : Type} [Fintype I] [DecidableEq I] {H : Hadamard I}

theorem inside (P : Displacements n H) {E : Word n → ℤ} (h : Pivots.Binary E)
    (hz : E (zero _) = 0) (hc : ∀ x, P.which x ≠ none → E x = 0) :
    ∃ B : Band H n, (∀ i, B.raw (zero _) i i = 0) ∧
      ∀ u j, B.value u j = fourier E u + P.offset u j := by
  let B : Band H n := {
    raw := fun x => .of fun i j =>
      (if i = j then (E x:ℝ) else 0) + P.extra x i j
    binary := by
      intro x i j
      by_cases he : P.which x = none
      · by_cases hi : i = j
        · rcases h x with eq|eq <;> simp [Displacements.extra,he,eq,hi]
        · simp [Displacements.extra,he,hi]
      · simpa [hc x he] using P.binary x i j
    symmetric := by
      intro x i j
      simp only [of_apply,eq_comm (a := i),P.symmetric x i j]
    coeff := fun j x => E x + H.q * P.digit j x
    action := by
      intro x i j
      simp only [of_apply,add_mul,sum_add_distrib,ite_mul,zero_mul,sum_ite_eq,mem_univ,
        ↓reduceIte,P.action,Int.cast_add,Int.cast_mul,Int.cast_natCast]
      ring }
  refine ⟨B,?_,?_⟩
  · intro i
    simp [B,Displacements.extra,hz,P.origin]
  · intro u j
    simp only [B,Band.value,Displacements.offset,fourier,mul_add,
      mul_left_comm (char _ _) (↑H.q),sum_add_distrib,← mul_sum]

end JointLift
end A57.Witness
end
