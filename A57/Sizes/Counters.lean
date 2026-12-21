import A57.Sizes.Entries
import A57.Sizes.Coefficients

/-!
# The arithmetic count for three simultaneous cutoffs
-/
set_option autoImplicit false
noncomputable section
namespace A57.Sizes
open Finset Matrix
open scoped Classical

variable {n : ℕ}

def size (n : ℕ) := n*n+n+1
def threshold (n : ℕ) := cap (size n) + cap (size n) + cap (size n)

def atOrder (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  array (atPoint (@slot n) (2*size n) (threshold n))

/-- All three arguments of the coefficients use the same square array. -/
def below (o : Fin n) (a b c : ℕ) : ℤ :=
  let M := atOrder n
  zeros (@slot n) (2*size n) (threshold n)
    (coefficient (cross M) a + coefficient (wide M) b + coefficient (anchored o M) c)

def joint (o : Fin n) (a b c : ℕ) : Fn (Pair n) := fun x =>
  volume (cross (array x)) a + volume (wide (array x)) b + volume (anchored o (array x)) c

theorem joint_bound (o : Fin n) (a b c : ℕ) :
    Bound (2*size n) (threshold n) (joint o a b c) := by
  have hp : 1 ≤ size n := by unfold size; omega
  have hi : Fintype.card (Fin n × Fin n) ≤ size n := by simp [size]; omega
  have hj : Fintype.card ((Fin n × Fin n) ⊕ Fin n) ≤ size n := by simp [size]
  have hk : Fintype.card (Fin n) ≤ size n := by simp [size]; omega
  exact ((volume_bound (fun x => cross (array x)) hp hi hi cross_small a).add
    (volume_bound (fun x => wide (array x)) hp hi hj wide_small b)).add
    (volume_bound (fun x => anchored o (array x)) hp hi hk (anchor_small o) c)

theorem below_eq (o : Fin n) (a b c : ℕ) :
    below o a b c =
      ((univ.filter fun v => joint o a b c (input v) = 0).card : ℤ) := by
  simp only [below,coefficient_eq]
  have ht : ∀ v, 0 ≤ joint o a b c (input v) := by
    intro v
    rw [joint]
    exact add_nonneg (add_nonneg (volume_int _ _) (volume_int _ _)) (volume_int _ _)
  have he := zeros_eq (@slot_injective n) (joint_bound o a b c) ht
  unfold atOrder
  simpa only [joint] using he

end A57.Sizes
end
