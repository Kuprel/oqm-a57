import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Rank bounds under reduction and Frobenius
-/
set_option autoImplicit false
noncomputable section
namespace A57.Parity
open Finset Matrix
open scoped Classical

open Module Submodule
variable {I J K L R : Type*} [Fintype I] [Fintype J] [Field K] [Field L] [CommRing R]

theorem full_rows (M : Matrix I J K) {k : ℕ} (hk : k ≤ M.rank) :
    ∃ f : Fin k → I, LinearIndependent K (M.submatrix f id).row := by
  obtain ⟨b,_,_,hb,h⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty K M.row) (Set.empty_subset Set.univ)
  have ht : M.rank ≤ b.toFinset.card := by
    rw [Set.image_univ] at hb
    have he : Set.range (fun x : b => M.row x.val) = M.row '' b := by ext; simp
    rw [M.rank_eq_finrank_span_row,Set.toFinset_card,← finrank_span_eq_card h.linearIndependent,he]
    exact finrank_mono (span_le.mpr hb)
  obtain ⟨s,hs,he⟩ := exists_subset_card_eq (hk.trans ht)
  let e := (Fintype.equivFinOfCardEq ((Fintype.card_coe s).trans he)).symm
  have hi : LinearIndepOn K M.row (s : Set I) := h.mono (fun i hi => Set.mem_toFinset.mp (hs hi))
  exact ⟨fun i => (e i).val,hi.linearIndependent.comp e e.injective⟩

theorem full_minor (M : Matrix I J K) :
    ∃ (f : Fin M.rank → I) (g : Fin M.rank → J), (M.submatrix f g).det ≠ 0 := by
  obtain ⟨f,hf⟩ := full_rows M le_rfl
  obtain ⟨g,hg⟩ := full_rows (M.submatrix f id)ᵀ
    (show M.rank ≤ _ by rw [rank_transpose,hf.rank_matrix,Fintype.card_fin])
  refine ⟨f,g,?_⟩
  rw [← det_transpose,← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,
    ← linearIndependent_rows_iff_isUnit]
  exact hg

/-- A nonzero minor in the residue field is nonzero upstairs. -/
theorem rank_drop (M : Matrix I J R) (f : R →+* K) (g : R →+* L)
    (hg : Function.Injective g) : (M.map f).rank ≤ (M.map g).rank := by
  obtain ⟨u,v,h⟩ := full_minor (M.map f)
  have hn : (M.submatrix u v).det ≠ 0 := by
    intro he
    apply h
    change (f.mapMatrix (M.submatrix u v)).det = 0
    rw [← RingHom.map_det,he,map_zero]
  have hw : ((M.map g).submatrix u v).det ≠ 0 := by
    change (g.mapMatrix (M.submatrix u v)).det ≠ 0
    rw [← RingHom.map_det]
    exact (map_ne_zero_iff g hg).mpr hn
  have hl := (M.map g).rank_submatrix_le u v
  rwa [rank_of_det_ne_zero hw,Fintype.card_fin] at hl

theorem rank_frobenius [CharP K 2] (M : Matrix I J K) :
    M.rank ≤ (M.map (frobenius K 2)).rank :=
  rank_drop M (RingHom.id K) _ (frobenius K 2).injective

end A57.Parity
end
