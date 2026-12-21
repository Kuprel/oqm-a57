import Witness.Hadamard

/-!
# Hadamard inputs

We include the normalized matrix of order two and prove doubling
directly. A concrete order-twelve matrix is checked with integer sums.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Matrix Finset

def Has (h : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I), Nonempty (Hadamard I) ∧ Fintype.card I = h

def two : Hadamard Bool where
  C := .of fun a b => if a && b then -1 else 1
  unit := false
  ones i := by cases i <;> simp
  entry i j := by cases i <;> cases j <;> simp
  q := 1
  positive := by decide
  size := by simp
  inner i j := by cases i <;> cases j <;> norm_num [Fintype.sum_bool]

theorem Has.two : Has 2 := ⟨Bool,inferInstance,inferInstance,⟨Witness.two⟩,Fintype.card_bool⟩

namespace Hadamard
variable {I : Type} [Fintype I] [DecidableEq I] (H : Hadamard I)

def double : Hadamard (I × Bool) where
  C := .of fun i j => H.C i.1 j.1 * two.C i.2 j.2
  unit := (H.unit,false)
  ones i := by
    have e : two.C i.2 false = 1 := two.ones _
    simp [H.ones,e]
  entry i j := by
    rcases H.entry i.1 j.1 with h|h <;> rcases two.entry i.2 j.2 with g|g <;> simp [h,g]
  q := 2*H.q
  positive := by have := H.positive; omega
  size := by rw [Fintype.card_prod,Fintype.card_bool,H.size]; ring
  inner i j := by
    rcases i with ⟨i,a⟩
    rcases j with ⟨j,b⟩
    rw [Fintype.sum_prod_type]
    simp only [of_apply,mul_mul_mul_comm (H.C _ _) _ (H.C _ _),← mul_sum,two.inner,
      ← sum_mul,H.inner]
    have hq : two.q = 1 := rfl
    by_cases e : i = j <;> by_cases g : a = b <;> simp [e,g,hq]
    ring

end Hadamard

theorem Has.double {h : ℕ} (hh : Has h) : Has (h*2) := by
  obtain ⟨I,_,_,⟨H⟩,rfl⟩ := hh
  exact ⟨I × Bool,inferInstance,inferInstance,⟨H.double⟩,by simp⟩

namespace Twelve

def entry (i j : Fin 12) : ℤ :=
  if i = 0 ∨ j = 0 ∨ (i.val + 11 - j.val) % 11 ∈ [1,3,4,5,9] then 1 else -1

set_option maxHeartbeats 5000000 in
theorem inner : ∀ i j, ∑ k : Fin 12, entry k i * entry k j = if i = j then (12:ℤ) else 0 := by
  decide +kernel

def matrix : Hadamard (Fin 12) where
  C := .of fun i j => (entry i j : ℝ)
  unit := 0
  ones i := by simp [entry]
  entry i j := by
    simp only [of_apply,entry]
    split <;> simp
  q := 6
  positive := by decide
  size := by simp
  inner i j := by
    have h := congrArg (Int.cast : ℤ → ℝ) (inner i j)
    norm_num [apply_ite] at h ⊢
    exact h

end Twelve

theorem Has.twelve : Has 12 :=
  ⟨Fin 12,inferInstance,inferInstance,⟨Twelve.matrix⟩,Fintype.card_fin 12⟩

end A57.Witness
end
