import A57.Sixteen.Count
import A57.Sixteen.Degree

/-!
# Two average states without integer eigenvalues

Let a connected graph have average mixing matrix of rank two with at
most two distinct rows. If its adjacency matrix has no integer
eigenvalue, the number of vertices is four, eight or a multiple of
sixteen. All eigenvalues are then quadratic irrationals, the two
classes are equally large and each carries a Hadamard matrix of signs.
-/
set_option autoImplicit false
noncomputable section
namespace A57
open Finset SpectralMixing A57.Order
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

theorem quadratic_sides (hc : G.Connected) (hr : (timeAverage G).rank = 2)
    (ht : (univ.image (timeAverage G).row).card ≤ 2)
    (hz : ∀ z : ℤ, ¬ (G.adjMatrix ℝ).charpoly.IsRoot (z : ℝ)) :
    ∃ D : Modes (G.adjMatrix ℝ), ∃ _ : Signs.Sides D, ∀ i, ¬ whole (D.energy i) := by
  let _ := hc.nonempty
  rw [SpectralMixing.timeAverage_eq] at hr
  obtain ⟨D,hs,hd⟩ :=
    (SpectralMixing.modes (SpectralMixing.adjacency_hermitian G)).exists_split hr
  rw [Signs.actual D] at ht
  obtain ⟨S⟩ := Signs.sides hs hd ht
  refine ⟨D,S,fun i hi => ?_⟩
  obtain ⟨z,hz'⟩ := hi
  have hm : D.energy i ∈ (G.adjMatrix ℝ).charpoly.roots := by
    rw [D.roots_modes]
    exact Multiset.mem_map_of_mem _ (mem_univ_val i)
  rw [hz'] at hm
  exact hz z (Polynomial.mem_roots'.mp hm).2

/-- Two states and no integer eigenvalue leave the orders four, eight
and the multiples of sixteen. -/
theorem quadratic_order (hc : G.Connected) (hr : (timeAverage G).rank = 2)
    (ht : (univ.image (timeAverage G).row).card ≤ 2)
    (hz : ∀ z : ℤ, ¬ (G.adjMatrix ℝ).charpoly.IsRoot (z : ℝ)) :
    Fintype.card V = 4 ∨ Fintype.card V = 8 ∨ 16 ∣ Fintype.card V := by
  obtain ⟨D,S,hw⟩ := quadratic_sides hc hr ht hz
  exact S.orders hw

/-- Under the same hypotheses each class holds half of the vertices. -/
theorem quadratic_classes (hc : G.Connected) (hr : (timeAverage G).rank = 2)
    (ht : (univ.image (timeAverage G).row).card ≤ 2)
    (hz : ∀ z : ℤ, ¬ (G.adjMatrix ℝ).charpoly.IsRoot (z : ℝ)) (v : V) :
    2 * (univ.filter fun u => (timeAverage G).row u = (timeAverage G).row v).card =
      Fintype.card V := by
  obtain ⟨D,S,hw⟩ := quadratic_sides hc hr ht hz
  obtain ⟨_,h2,h3⟩ := S.halves hw
  have e : (S.level (S.side v)).card = (S.level false).card := by
    cases S.side v
    · rfl
    · exact h2
  rw [Signs.actual D]
  simp only [← S.same]
  change 2 * (S.level (S.side v)).card = Fintype.card V
  rw [e,h3]

end A57
end
