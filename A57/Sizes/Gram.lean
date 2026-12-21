import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Nonnegative determinant coefficients detect all rank cutoffs
-/
set_option autoImplicit false
noncomputable section
namespace A57.Sizes
open Finset Matrix
open scoped Classical

open Module Submodule
variable {I J R : Type*} [Fintype I] [DecidableEq I] [Fintype J] [CommRing R]

def volume (M : Matrix I J R) (k : ℕ) : R :=
  ∑ s ∈ univ.powersetCard k, ((M * Mᵀ).submatrix
    (Subtype.val : s → I) (Subtype.val : s → I)).det

theorem volume_coeff (M : Matrix I J R) (k : ℕ) :
    volume M k =
      (1 + (Polynomial.X : Polynomial R) • (M * Mᵀ).map Polynomial.C).det.coeff k :=
  (coeff_det_one_add_X_smul_eq_sum_minors (M * Mᵀ) k).symm

theorem volume_map {T : Type*} [CommRing T] (f : R →+* T) (M : Matrix I J R) (k : ℕ) :
    f (volume M k) = volume (M.map f) k := by
  rw [volume,volume,map_sum]
  apply sum_congr rfl
  intro s _
  rw [RingHom.map_det]
  change ((M * Mᵀ).map f |>.submatrix (Subtype.val : s → I) (Subtype.val : s → I)).det = _
  rw [Matrix.map_mul]
  rfl

omit [DecidableEq I] in
theorem row_basis (M : Matrix I J ℝ) {k : ℕ} (hk : k ≤ M.rank) :
    ∃ s : Finset I, s.card = k ∧ LinearIndepOn ℝ M.row (s : Set I) := by
  obtain ⟨b,_,_,hb,h⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty ℝ M.row) (Set.empty_subset Set.univ)
  have ht : M.rank ≤ b.toFinset.card := by
    rw [Set.image_univ] at hb
    have he : Set.range (fun x : b => M.row x.val) = M.row '' b := by ext; simp
    rw [M.rank_eq_finrank_span_row,Set.toFinset_card,← finrank_span_eq_card h.linearIndependent,he]
    exact finrank_mono (span_le.mpr hb)
  obtain ⟨s,hs,he⟩ := exists_subset_card_eq (hk.trans ht)
  exact ⟨s,he,h.mono (fun i hi => Set.mem_toFinset.mp (hs hi))⟩

theorem sub_nonneg (M : Matrix I J ℝ) (s : Finset I) :
    0 ≤ ((M * Mᵀ).submatrix (Subtype.val : s → I) (Subtype.val : s → I)).det := by
  have h := posSemidef_self_mul_conjTranspose M
  rw [conjTranspose_eq_transpose_of_trivial] at h
  exact (h.submatrix _).det_nonneg

omit [Fintype I] in
theorem independent_full (M : Matrix I J ℝ) (s : Finset I)
    (h : LinearIndepOn ℝ M.row (s : Set I)) :
    ((M * Mᵀ).submatrix (Subtype.val : s → I) (Subtype.val : s → I)).det ≠ 0 := by
  let N : Matrix s J ℝ := M.submatrix Subtype.val id
  have hi : LinearIndependent ℝ N.row := h.linearIndependent
  have he : (N * Nᵀ).rank = Fintype.card s := by rw [rank_self_mul_transpose,hi.rank_matrix]
  rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,← linearIndependent_rows_iff_isUnit]
  rw [linearIndependent_iff_card_eq_finrank_span]
  rw [rank_eq_finrank_span_row] at he
  exact he.symm

theorem nonneg (M : Matrix I J ℝ) (k : ℕ) : 0 ≤ volume M k :=
  sum_nonneg fun s _ => sub_nonneg M s

theorem volume_zero (M : Matrix I J ℝ) (k : ℕ) : volume M k = 0 ↔ M.rank < k := by
  rw [volume,sum_eq_zero_iff_of_nonneg (fun s _ => sub_nonneg M s)]
  constructor
  · intro hz
    by_contra! hk
    obtain ⟨s,he,h⟩ := row_basis M hk
    exact independent_full M s h (hz s (mem_powersetCard.mpr ⟨subset_univ _,he⟩))
  · intro h s hs
    by_contra he
    have ht := (M * Mᵀ).rank_submatrix_le (Subtype.val : s → I) (Subtype.val : s → I)
    rw [rank_of_det_ne_zero he,Fintype.card_coe,(mem_powersetCard.mp hs).2,
      rank_self_mul_transpose] at ht
    exact h.not_ge ht

end A57.Sizes
end
