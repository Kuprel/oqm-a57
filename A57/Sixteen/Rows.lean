import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination

/-!
# Three orthogonal sign rows

Both order arguments use the same Hadamard divisibility test. The
product below is four at columns where the three signs agree and zero
elsewhere. Summing it gives the squared length of the first row.
-/
set_option autoImplicit false

namespace A57
open Finset

theorem four_dvd_agreement {a b c : ℤ} (ha : a = 1 ∨ a = -1)
    (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1) :
    (4 : ℤ) ∣ (1 + a * b) * (1 + a * c) := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;> decide

theorem four_dvd_of_sign_rows {ι : Type*} (I : Finset ι) (a b c : ι → ℤ) {m : ℕ}
    (ha : ∀ i, a i = 1 ∨ a i = -1) (hb : ∀ i, b i = 1 ∨ b i = -1)
    (hc : ∀ i, c i = 1 ∨ c i = -1)
    (haa : ∑ i ∈ I, a i * a i = (m : ℤ))
    (hab : ∑ i ∈ I, a i * b i = 0) (hac : ∑ i ∈ I, a i * c i = 0)
    (hbc : ∑ i ∈ I, b i * c i = 0) : 4 ∣ m := by
  have sum : ∑ i ∈ I, (1 + a i * b i) * (1 + a i * c i) = (m : ℤ) := by
    have expand (i : ι) (_ : i ∈ I) :
        (1 + a i * b i) * (1 + a i * c i) =
          a i * a i + a i * b i + a i * c i + b i * c i := by
      have sq : a i * a i = 1 := by rcases ha i with h|h <;> simp [h]
      linear_combination (b i * c i - 1) * sq
    rw [sum_congr rfl expand]
    simp only [sum_add_distrib, haa, hab, hac, hbc, add_zero]
  have h : (4 : ℤ) ∣ (m : ℤ) := by
    rw [← sum]
    exact dvd_sum fun i _ => four_dvd_agreement (ha i) (hb i) (hc i)
  exact_mod_cast h

end A57
