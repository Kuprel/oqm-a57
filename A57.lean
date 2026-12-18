import math.SpectralMixing

namespace A57
open SpectralMixing

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The A57 rank-two recognition criterion. Connectivity is unnecessary. -/
theorem rank_two [Nonempty V] :
    (averageMixing G).rank = 2 ↔ RankTwoTest (G.adjMatrix ℝ) :=
  symmetric_classification (adjacency_hermitian G)

end A57
