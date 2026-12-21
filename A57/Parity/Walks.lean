import A57.Parity.Chart
import A57.Parity.Minors

/-!
# Putting normalized columns and walk vectors in one matrix
-/
set_option autoImplicit false
noncomputable section
namespace A57.Parity
open Finset Matrix
open scoped Classical

open SpectralMixing IsLocalRing
variable {V J : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {R : ValuationSubring ℝ} {D : Modes (G.adjMatrix ℝ)}

def joint {K : Type*} [Field K] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Q : Matrix V V K) (k : J → ℕ) : Matrix V (V ⊕ J) K :=
  Matrix.of fun u => Sum.elim (Q u) fun j => ((G.adjMatrix K ^ k j).mulVec 1) u

theorem walk_square {K : Type*} [Field K] [CharP K 2] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (u : V) :
    (G.adjMatrix K ^ (2*k)) u u =
      frobenius K 2 (((G.adjMatrix K ^ k).mulVec 1) u) := by
  rw [two_mul,pow_add,Matrix.mul_apply,mulVec,dotProduct,map_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [((G.isSymm_adjMatrix).pow k).apply v u,Pi.one_apply,mul_one,frobenius_def,sq]

namespace Chart
variable (T : Chart R D) (k : J → ℕ)

def lift : Matrix V (V ⊕ J) R :=
  Matrix.of fun u => Sum.elim (fun i => (T.q u i)^2)
    fun j => (G.adjMatrix R ^ (2*k j)) u u

def weights : Matrix V (V ⊕ J) ℝ :=
  Matrix.of fun i => Sum.elim (fun j => if i = j then (T.a i ^ 2)⁻¹ else 0)
    fun j => D.energy i ^ (2*k j)

theorem at_real : (T.lift k).map R.subtype =
    (D.feature.submatrix id (fun i => (i,i))) * T.weights k := by
  ext u b
  rcases b with i|j
  · simp only [lift,weights,Matrix.map_apply,of_apply,Sum.elim_inl,map_pow,Matrix.mul_apply,
      submatrix_apply,id_eq,D.diag_entry,mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true]
    rw [← T.spec,mul_pow,mul_assoc,mul_inv_cancel₀ (pow_ne_zero 2 (T.nz i)),mul_one]
  · have he : R.subtype ((G.adjMatrix R ^ (2*k j)) u u) = (G.adjMatrix ℝ ^ (2*k j)) u u := by
      change ((G.adjMatrix R ^ (2*k j)).map R.subtype) u u = _
      rw [Matrix.map_pow,adj_map]
    simp only [lift,weights,Matrix.map_apply,of_apply,Sum.elim_inr,he,D.power_entry,Matrix.mul_apply,
      submatrix_apply,id_eq,D.diag_entry]
    exact sum_congr rfl fun i _ => by ring

theorem at_two [CharP (ResidueField R) 2] : (T.lift k).map (residue R) =
    (joint G T.vector k).map (frobenius (ResidueField R) 2) := by
  ext u b
  rcases b with i|j
  · simp only [lift,joint,vector,Matrix.map_apply,of_apply,Sum.elim_inl,map_pow,frobenius_def]
  · change ((G.adjMatrix R ^ (2*k j)).map (residue R)) u u = _
    rw [Matrix.map_pow,adj_map,walk_square]
    rfl

theorem rank_joint [Fintype J] [CharP (ResidueField R) 2] :
    (joint G T.vector k).rank ≤ (timeAverage G).rank := by
  refine (rank_frobenius _).trans ?_
  rw [← T.at_two]
  refine (rank_drop _ _ _ R.subtype_injective).trans ?_
  rw [T.at_real,timeAverage_eq,averageMixing,Modes.mixing_independent _ D,D.gram,
    rank_self_mul_transpose]
  exact (rank_mul_le_left _ _).trans (D.feature.rank_submatrix_le _ _)

end Chart

end A57.Parity
end
