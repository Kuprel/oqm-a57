import A57.TwoLayer.States

/-!
# Quadratic spectrum and equally sized classes
-/
set_option autoImplicit false
noncomputable section
namespace A57.TwoLayer
open Finset Matrix
open scoped Classical

open SpectralMixing A57.Witness A57.Witness.Word A57.Witness.Double
variable {X : Type} [Fintype X] [DecidableEq X]

namespace Board
variable (P : Board X)

variable [DecidableRel P.graph.Adj]

theorem roots : (P.graph.adjMatrix ℝ).charpoly.roots.Nodup := by
  rw [P.data.roots_modes,Multiset.nodup_map_iff_inj_on univ.nodup]
  exact P.simple.injOn

theorem quadratic {r : ℝ} (hr : r ∈ _root_.spectrum ℝ (P.graph.adjMatrix ℝ)) :
    (minpoly ℚ r).natDegree = 2 := by
  rw [mem_spectrum_iff_isRoot_charpoly,← Polynomial.mem_roots
    (P.graph.adjMatrix ℝ).charpoly_monic.ne_zero,P.data.roots_modes] at hr
  obtain ⟨w,_,rfl⟩ := Multiset.mem_map.mp hr
  exact A57.TwoLayer.degree_of_block (P.equation w.1 w.2) (P.irrational w)

theorem equal_size (u : Vertex X) :
    (univ.filter fun v => (timeAverage P.graph).row v = (timeAverage P.graph).row u).card =
    Fintype.card X := by
  convert layer_size _ P.state u using 2
  ext v
  simp

end Board

end A57.TwoLayer
end
