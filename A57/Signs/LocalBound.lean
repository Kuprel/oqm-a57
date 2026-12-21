import A57.Signs.Projection

/-!
# A local bound for a nontrivial stabilizer

The shifted adjacency 2A+I has entries from zero to two and diagonal
one. Its projection onto the negative modes lives on the moved set,
with entries bounded by one and diagonal bounded by one half.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Signs
open Matrix Finset SpectralMixing SpectralMixing.Layers A57.Order
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : Modes (G.adjMatrix ℝ)}
  {S : Sides D} {e : symmetries G}

def shift (D : Modes (G.adjMatrix ℝ)) (i : V) := 2 * D.energy i + 1

theorem shift_entry (D : Modes (G.adjMatrix ℝ)) (u v : V) :
    form D.Q (shift D) u v =
      if u = v then 1 else if G.Adj u v then 2 else 0 := by
  have h : form D.Q (shift D) = (2 : ℝ) • G.adjMatrix ℝ + 1 := by
    have h₁ : form D.Q 1 = 1 := by
      ext i j
      simpa [Layers.entry] using (D.power_entry 0 i j).symm
    rw [show shift D = (2 : ℝ) • D.energy + 1 from rfl,map_add,map_smul,h₁]
    exact congrArg (fun A : Matrix V V ℝ => (2 : ℝ) • A + 1) D.decomp.symm
  rw [h]
  by_cases he : u = v
  · simp [he,SimpleGraph.adjMatrix_apply]
  · by_cases ha : G.Adj u v <;> simp [he,ha,SimpleGraph.adjMatrix_apply]

namespace Sides.Action
variable (E : S.Action e)

theorem bound (u v : V) : form D.Q (E.cut (shift D)) u v ^ 2 ≤
    1 - (if u = v then 3/4 else 0) := by
  rw [E.project,shift_entry,shift_entry]
  split_ifs <;> norm_num

theorem local_estimate :
    (∑ i ∈ E.neg, cost (D.energy i)) ≤ ((moved e).card : ℝ) * ((moved e).card - 3/4 : ℝ) := by
  change (∑ i ∈ E.neg, shift D i ^ 2) ≤ _
  rw [E.norm]
  calc
    _ ≤ ∑ u ∈ moved e, ∑ v ∈ moved e, (1 - if u = v then (3 : ℝ)/4 else 0) :=
      sum_le_sum fun _ _ => sum_le_sum fun _ _ => E.bound _ _
    _ = ∑ _u ∈ moved e, ((moved e).card - 3/4 : ℝ) := by
      exact sum_congr rfl fun u hu => by simp [sum_sub_distrib,hu]
    _ = _ := by rw [sum_const,nsmul_eq_mul]

theorem small {u : V} (hu : e.val u = u) : E.neg.card ≤ 2 := by
  have h := (E.cubic hu).trans (mul_le_mul_of_nonneg_left E.local_estimate
    (show (0 : ℝ) ≤ 3 by norm_num))
  rw [threshold,E.dimension] at h
  push_cast at h
  by_contra! hn
  have ht : 3 ≤ (E.neg.card : ℝ) := by exact_mod_cast hn
  have hc : 0 < (E.neg.card : ℝ) * (4*(E.neg.card : ℝ)*((E.neg.card : ℝ)-3)+7/2) := by
    have : 0 ≤ (E.neg.card : ℝ) - 3 := by linarith
    have : 0 < (E.neg.card : ℝ) := by linarith
    positivity
  nlinarith

include E in
theorem free {i j : V} (P : S.Patterns i j) {u : V} (hu : e.val u = u) : e = 1 := by
  by_contra h
  have hl := E.lower P hu h
  have hs := E.small hu
  rw [E.dimension] at hl
  omega

end Sides.Action
end A57.Signs
end
