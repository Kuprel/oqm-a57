import math.MixingDegrees
import A57.TwoLayer.Spectrum

/-!
# Connectivity and the two side profiles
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

theorem nonzero (x w : Vertex X) : P.data.Q x w ≠ 0 :=
  mul_ne_zero (P.F.ne x.1 w.1) (P.full w.1 x.2 w.2)

theorem projection (x y : Vertex X) : P.data.proj (P.data.energy x) x y ≠ 0 := by
  classical
  have he : (univ.filter fun w => P.data.energy w = P.data.energy x) = {x} := by
    ext w
    simp [P.simple.eq_iff]
  rw [Modes.proj,he,sum_singleton]
  exact mul_ne_zero (P.nonzero x x) (P.nonzero y x)

theorem connected : P.graph.Connected := by
  classical
  have : Nonempty (Vertex X) := ⟨(P.F.origin,0)⟩
  constructor
  intro x y
  by_contra hn
  have hz (k : ℕ) : (P.graph.adjMatrix ℝ ^ k) x y = 0 := by
    have : IsEmpty {p : P.graph.Walk x y | p.length = k} := ⟨fun p => hn ⟨p.val⟩⟩
    simp [count_walks]
  apply P.projection x y
  rw [P.data.proj_as_poly (univ.image P.data.energy)
    (fun i => mem_image_of_mem _ (mem_univ i))]
  simp [hz]

theorem average : timeAverage P.graph = P.data.mixing :=
  timeAverage_modes P.graph P.data

theorem same_side {x y : Vertex X} (h : x.2 = y.2) :
    P.data.feature.row x = P.data.feature.row y := by
  funext ij
  rcases ij with ⟨i,j⟩
  by_cases he : P.data.energy i = P.data.energy j
  · have hi := P.simple he
    subst j
    rw [row_apply,row_apply,Modes.diag_entry,Modes.diag_entry]
    change P.Q x i ^ 2 = P.Q y i ^ 2
    rw [P.entry_square,P.entry_square,h]
  · simp [Matrix.row,Modes.feature,he]

end Board

end A57.TwoLayer
end
