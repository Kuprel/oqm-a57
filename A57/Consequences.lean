import A57
import math.MixingMultiplicity
import math.MixingTrees

/-!
# Consequences in the companion note

All multiplicities refer to the characteristic polynomial over the reals.
A complete family of representatives encodes the number of strong
cospectrality classes. No restriction on the order unless displayed.
-/

set_option autoImplicit false
noncomputable section
namespace A57
open SpectralMixing SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem multiplicity [Nonempty V] (r : ℝ) :
    (G.adjMatrix ℝ).charpoly.rootMultiplicity r ≤ (averageMixing G).rank ∧
      ((averageMixing G).rank = (G.adjMatrix ℝ).charpoly.rootMultiplicity r ↔
        ∃ a : Fin ((G.adjMatrix ℝ).charpoly.rootMultiplicity r) → V,
          (∀ i j, WalkSwap (G.adjMatrix ℝ) (a i) (a j) ↔ i = j) ∧
          ∀ u, ∃ i, WalkSwap (G.adjMatrix ℝ) u (a i)) :=
  (modes (adjacency_hermitian G)).multiplicity r

theorem repeated_structure (hc : G.Connected) (hr : (averageMixing G).rank = 2)
    (r : ℝ) (hrep : 1 < (G.adjMatrix ℝ).charpoly.rootMultiplicity r) :
    (G.adjMatrix ℝ).charpoly.rootMultiplicity r = 2 ∧ (∃ z : ℤ, r = (z : ℝ)) ∧
      ∀ a, Even (univ.filter (fun u => WalkSwap (G.adjMatrix ℝ) u a)).card :=
  Modes.repeated_structure hc hr r hrep

theorem degree_formula {a b : V} (hne : G.degree a ≠ G.degree b)
    (hr : (averageMixing G).rank = 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ u v, averageMixing G u v =
      1 / (Fintype.card V : ℝ) + c * centeredDegree G u * centeredDegree G v := by
  let _ : Nonempty V := ⟨a⟩
  exact (modes (adjacency_hermitian G)).degree_formula hne hr

theorem leaf_simple (hc : G.Connected) (hn : 3 ≤ Fintype.card V)
    (hr : (averageMixing G).rank = 2) {x : V} (hx : G.degree x = 1) :
    (G.adjMatrix ℝ).charpoly.roots.Nodup :=
  simple_at_leaf hc hn hr hx

theorem rank_two_trees (ht : G.IsTree) :
    (averageMixing G).rank = 2 ↔
      Nonempty (G ≃g pathGraph 3) ∨ Nonempty (G ≃g pathGraph 4) :=
  Leaf.tree_iff ht

end A57
end
