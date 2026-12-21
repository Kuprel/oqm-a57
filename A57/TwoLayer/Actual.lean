import A57.TwoLayer.Relabel
import A57.TwoLayer.Roots

/-!
# The walk statement for every certified board
-/
set_option autoImplicit false
noncomputable section
namespace A57.TwoLayer
open Finset Matrix
open scoped Classical

open SpectralMixing A57.Witness A57.Witness.Word A57.Witness.Double
variable {X : Type} [Fintype X] [DecidableEq X]

open Filter Topology

/-- The common spectral conclusion and the unique time-average matrix.
The binary family also prescribes the two vertex degrees. -/
def Realization {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (N : ℕ) : Prop :=
      (G.adjMatrix ℝ).charpoly.roots.Nodup ∧
      (∀ r ∈ _root_.spectrum ℝ (G.adjMatrix ℝ), (minpoly ℚ r).natDegree = 2) ∧
      ∃! M : Matrix V V ℝ, (∀ u v, Tendsto (fun T : ℝ =>
        (∫ t in 0..T, ‖NormedSpace.exp (((t : ℂ) * Complex.I) • G.adjMatrix ℂ) u v‖ ^ 2)
          / T) atTop (𝓝 (M u v))) ∧ M.rank = 2 ∧ (univ.image M.row).card = 2 ∧
            (∀ u, (univ.filter fun v => M.row v = M.row u).card * 2 = N) ∧
            (∀ u v, M.row u = M.row v ↔ G.degree u = G.degree v)

def Achieved (N : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V), Fintype.card V = N ∧
    ∃ G : SimpleGraph V, G.Connected ∧ Realization G N

namespace Board
variable (P : Board X)

theorem vertices (X : Type) [Fintype X] : Fintype.card (Vertex X) = Fintype.card X * 2 := by
  rw [Fintype.card_prod,Fintype.card_fin]

theorem realization : Realization P.graph (Fintype.card X * 2) := by
  refine ⟨P.roots,fun _ h => P.quadratic h,?_⟩
  rw [← walk_property]
  refine ⟨P.rank,P.count,?_,?_⟩
  · intro u
    rw [P.equal_size]
  · intro u v
    have hd : P.graph.degree u = P.graph.degree v ↔
        (P.graph.degree u:ℝ) = (P.graph.degree v:ℝ) := by simp
    have h0 : (P.h P.F.origin:ℝ) ≠ 0 := by
      have := (P.odd P.F.origin).2
      exact_mod_cast (by omega : P.h P.F.origin ≠ 0)
    rw [P.state,hd,P.valency,P.valency,add_right_inj,mul_left_inj' h0,Fin.ext_iff]
    simp

include P in
theorem actual : Achieved (Fintype.card X * 2) ∧ 0 < Sizes.number (Fintype.card X * 2) 2 := by
  refine ⟨?_,TwoLayer.positive (vertices X) P.connected P.rank⟩
  exact ⟨Vertex X,inferInstance,inferInstance,vertices X,P.graph,P.connected,P.realization⟩

end Board

end A57.TwoLayer
end
