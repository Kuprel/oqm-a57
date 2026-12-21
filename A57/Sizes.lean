import A57.Sizes.Orders

/-!
# Arithmetic of the graph orders

The expression Sizes.number n r uses six determinants of order n².
The scalar entries and the selected digit use only integer operations.
All r use the same determinants. The sizes of the integers grow very
rapidly. No complexity bound in the bit model is intended.

This theorem concerns labelled graphs, with no additional marks.
-/
set_option autoImplicit false
noncomputable section
namespace A57
open SpectralMixing Filter Topology
open scoped Classical

theorem order_count (n r : ℕ) :
    Sizes.number n r =
      (Nat.card {G : SimpleGraph (Fin n) // G.Connected ∧
        ∃! M : Matrix (Fin n) (Fin n) ℝ, (∀ u v, Tendsto (fun T : ℝ =>
          (∫ t in 0..T, ‖NormedSpace.exp (((t : ℂ) * Complex.I) • G.adjMatrix ℂ) u v‖ ^ 2) / T)
          atTop (𝓝 (M u v))) ∧ M.rank = r} : ℤ) := by
  simp only [← walk_rank_iff]
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Sizes.number_eq]

/-- The all-order expression, specialized to the question about rank two. -/
theorem which_orders (n : ℕ) :
    0 < Sizes.number n 2 ↔
      ∃ G : SimpleGraph (Fin n), G.Connected ∧
        ∃! M : Matrix (Fin n) (Fin n) ℝ, (∀ u v, Tendsto (fun T : ℝ =>
          (∫ t in 0..T, ‖NormedSpace.exp (((t : ℂ) * Complex.I) • G.adjMatrix ℂ) u v‖ ^ 2) / T)
          atTop (𝓝 (M u v))) ∧ M.rank = 2 := by
  simp only [← walk_rank_iff,Sizes.positive]

end A57
end
