import A57.Hankel.Search

/-!
# An executable count at each integer word and order

The program needs only rational arithmetic and finite sets. Each
nonsingular split gives the same answer. Taking the first one needs
at most n+1 determinant tests and one residue search per word.
The order sum is finite. The full word alphabet grows very rapidly.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Hankel
open Matrix Finset A57.Boundary Filter Topology
open scoped Classical Nat

/-- Each marked isomorphism class contributes exactly n! labelled pairs. -/
theorem labelled_count {n : ℕ} (w : Word (Fin n)) :
    Nat.card ↥(marked (decode w)) = evaluate w * Nat.factorial n := by
  rw [evaluate_eq,Boundary.labelled_count,Fintype.card_fin]

/-- A finite calculation from the order, with no spectral input. -/
theorem criterion (n : ℕ) :
    0 < total n ↔
      ∃ G : SimpleGraph (Fin n), G.Connected ∧
        ∃! B : Matrix (Fin n) (Fin n) ℝ, (∀ u v, Tendsto (fun T : ℝ =>
          (∫ t in 0..T, ‖NormedSpace.exp (((t : ℂ) * Complex.I) • G.adjMatrix ℂ) u v‖ ^ 2) / T)
          atTop (𝓝 (B u v))) ∧ B.rank = 2 := by
  rw [total_eq,Boundary.criterion]

end A57.Hankel
end
