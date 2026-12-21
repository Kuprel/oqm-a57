import A57.Spin.Properties

/-!
# A regular graph of rank two with a prescribed number of states
-/
set_option autoImplicit false
noncomputable section
namespace A57.Spin
open Finset Matrix
open scoped Classical

open SpectralMixing A57.Witness
variable {l : ℕ} {X : Type} [Fintype X] [DecidableEq X]

open Filter Topology

def Achieved (n s : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V), Fintype.card V = n ∧
    ∃ G : SimpleGraph V, G.Connected ∧ (∀ x y, G.degree x = G.degree y) ∧
      (G.adjMatrix ℝ).charpoly.roots.Nodup ∧
      (∃ r ∈ (G.adjMatrix ℝ).charpoly.roots, (minpoly ℚ r).natDegree = s) ∧
      ∃! M : Matrix V V ℝ, (∀ u v, Tendsto (fun T : ℝ =>
        (∫ t in 0..T, ‖NormedSpace.exp (((t : ℂ) * Complex.I) • G.adjMatrix ℂ) u v‖ ^ 2)
          / T) atTop (𝓝 (M u v))) ∧ M.rank = 2 ∧ (univ.image M.row).card = s ∧
            (∀ u, (univ.filter fun v => M.row v = M.row u).card * s = n)

namespace Layout
variable (L : Layout X l)

theorem equal_size [DecidableRel L.graph.Adj] (u : Spot X l) :
    (univ.filter fun v => (timeAverage L.graph).row v = (timeAverage L.graph).row u).card =
      Fintype.card X := by
  convert layer_size _ L.same u using 2
  ext v
  simp

theorem actual (hc : L.constant) : Achieved (Fintype.card X * 2^(l+1)) (2^(l+1)) := by
  refine ⟨Spot X l,inferInstance,inferInstance,?_,L.graph,
    L.connected,L.regular hc,L.roots,L.full,?_⟩
  · rw [Fintype.card_prod,card_side]
  · rw [← walk_property]
    refine ⟨L.rank,L.count,?_⟩
    intro u
    rw [L.equal_size]

end Layout

end A57.Spin
end
