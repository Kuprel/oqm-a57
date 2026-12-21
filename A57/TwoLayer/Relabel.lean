import A57.Sizes
import math.DistanceRegularGraphs

/-!
# Relabelling and the integer order test
-/
set_option autoImplicit false
noncomputable section
namespace A57.TwoLayer
open Finset Matrix
open scoped Classical

open SpectralMixing
variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
  {G : SimpleGraph V} [DecidableRel G.Adj]

theorem relabel (e : W ≃ V) (G : SimpleGraph V) [DecidableRel G.Adj] :
    (timeAverage (G.comap e)).rank = (timeAverage G).rank := by
  let D := modes (adjacency_hermitian G)
  let U := reindexAlgEquiv ℝ ℝ e.symm
  have tr : (U D.Q)ᵀ = U D.Qᵀ := rfl
  have hd : U (diagonal D.energy) = diagonal (D.energy ∘ e) := by
    ext i j
    change diagonal D.energy (e i) (e j) = _
    simp [diagonal_apply,e.injective.eq_iff]
  have ha : U (G.adjMatrix ℝ) = (G.comap e).adjMatrix ℝ := by
    ext i j
    change G.adjMatrix ℝ (e i) (e j) = _
    simp [SimpleGraph.adjMatrix_apply]
  let F : Modes ((G.comap e).adjMatrix ℝ) := {
    Q := U D.Q
    energy := D.energy ∘ e
    cols := by rw [tr,← map_mul,D.cols,map_one]
    rows := by rw [tr,← map_mul,D.rows,map_one]
    decomp := by rw [tr,← hd,← map_mul,← map_mul,← D.decomp,ha] }
  have he : F.feature = D.feature.submatrix e (Equiv.prodCongr e e) := rfl
  have hg : F.mixing = reindex e.symm e.symm D.mixing := by
    rw [F.gram,D.gram,he,transpose_submatrix,submatrix_mul_equiv]
    rfl
  rw [timeAverage_modes _ F,timeAverage_modes _ D,hg,rank_reindex]

theorem positive {n : ℕ} (hn : Fintype.card V = n)
    (hc : G.Connected) (hr : (timeAverage G).rank = 2) : 0 < Sizes.number n 2 := by
  let e : Fin n ≃ V := (Fintype.equivFinOfCardEq hn).symm
  refine (Sizes.positive n 2).mpr ⟨G.comap e,(SimpleGraph.Iso.comap e G).connected_iff.mpr hc,?_⟩
  convert (relabel e G).trans hr using 3

theorem small {n : ℕ} (h : 0 < Sizes.number n 2) : 2 < n := by
  obtain ⟨G,hc,hr⟩ := (Sizes.positive n 2).mp h
  have he : 2 ≤ Fintype.card (Fin n) := hr ▸ (timeAverage G).rank_le_card_width
  rw [Fintype.card_fin] at he
  by_contra hh
  have hn : Fintype.card (Fin n) = 2 := by rw [Fintype.card_fin]; omega
  rw [timeAverage_eq,order_two G hc hn] at hr
  omega

end A57.TwoLayer
end
