import A57.Spin.Probes

/-!
# All binary coordinates from absolute values
-/
set_option autoImplicit false
noncomputable section
namespace A57.Spin
open Finset Matrix
open scoped Classical

open A57.Witness A57.Witness.Double A57.Witness.Word
variable {l n m d g a b : ℕ}

namespace Probe
variable {hg : 100 ≤ g} (D : Output (probe hg))

theorem bit_value (q : Space g) (i : Chunk) (j : Fin g) :
    |D.v (i,.inr j) q| =
      if (atBit i j).view q = zero _ then 0 else 2^(5*g+2*j.val) :=
  D.mag _ _

theorem bit_zero (q : Space g) (i : Chunk) (j : Fin g) :
    D.v (i,.inr j) q = 0 ↔ (atBit i j).view q = zero _ := by
  rw [← abs_eq_zero,bit_value]
  split
  · simp_all
  · simp_all

theorem two_values (q : Space g) (i : Chunk) (j : Fin g) :
    D.v (i,.inr j) q = 0 ∨ |D.v (i,.inr j) q| = 2^(5*g+2*j.val) := by
  rw [bit_zero,bit_value]
  split <;> simp_all

theorem record_zero (i : Chunk) : record D (zero _) i = 0 := by
  exact sum_eq_zero fun j _ => (bit_zero D _ i j).mpr (Lens.view_zero _)

theorem record_dvd (q : Space g) (i : Chunk) :
    (2:ℤ)^(5*g) ∣ record D q i := by
  apply dvd_sum
  intro j _
  rcases two_values D q i j with h|h
  · rw [h]; exact dvd_zero _
  exact dvd_trans (pow_dvd_pow _ (Nat.le_add_right _ _)) (ord.pure h).dvd

theorem read {q r : Space g} (he : ∀ i, |record D q i| = |record D r i|) : q = r := by
  apply pieces_eq
  intro i j
  rw [← bit_zero D,← bit_zero D]
  exact digits (two_values D q i) (two_values D r i) (he i) j

end Probe

end A57.Spin
end
