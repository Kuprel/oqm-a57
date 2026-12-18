import A57
import math.DistanceRegularGraphs

namespace A57
open SpectralMixing

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]

/-- A57, full rank for primitive distance-regular graphs of every order except two. -/
theorem primitive_full_rank (hG : DistanceRegular G) (hP : Primitive G)
    (hn : Fintype.card V ≠ 2) : (averageMixing G).rank = Fintype.card V := by
  apply (modes (adjacency_hermitian G)).full_of_no_relation
  intro z hz
  obtain ⟨_,p,hp⟩ := hG
  exact no_alternation ⟨‹G.Connected›,p,hp⟩ hP hn z (hp.alternates ‹G.Connected› hz)

/-- Both directions and the small-order convention in one statement. -/
theorem primitive_rank (hG : DistanceRegular G) (hP : Primitive G) :
    (averageMixing G).rank = if Fintype.card V = 2 then 1 else Fintype.card V := by
  split
  · exact order_two G hG.1 ‹_›
  · exact primitive_full_rank G hG hP ‹_›

end A57
