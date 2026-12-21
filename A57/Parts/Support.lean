import A57.Parts.Mass

/-!
# A split column supported inside the support of a null vector
-/
set_option autoImplicit false
noncomputable section
namespace A57.Parts
open Finset Matrix
open scoped Classical

open SpectralMixing SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : Modes (G.adjMatrix ℝ)}
  {Y : Finset V} {i j u v : V}

theorem select (hi : D.Split) {x : V → ℝ} (hn : x ≠ 0)
    (hz : G.adjMatrix ℝ *ᵥ x = 0) :
    ∃ i, D.energy i = 0 ∧ ∀ u, x u = 0 → D.Q u i = 0 := by
  let w := D.Qᵀ *ᵥ x
  have hh : D.Q *ᵥ w = x := by unfold w; rw [mulVec_mulVec,D.rows,one_mulVec]
  have hdiag : diagonal D.energy *ᵥ w = 0 := by
    rw [D.decomp,← mulVec_mulVec,← mulVec_mulVec] at hz
    have h := congrArg D.Qᵀ.mulVec hz
    rw [mulVec_zero,mulVec_mulVec,D.cols,one_mulVec] at h
    exact h
  have he (i) : D.energy i * w i = 0 := by
    simpa [Matrix.mulVec,dotProduct,diagonal_apply] using congrFun hdiag i
  obtain ⟨i,hw⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hn (by rw [← hh,show w = 0 from funext h,mulVec_zero])
  have hi' := (mul_eq_zero.mp (he i)).resolve_right hw
  refine ⟨i,hi',fun u hu => ?_⟩
  by_contra hne
  have hx : ∑ j, D.Q u j * w j = 0 := (congrFun hh u).trans hu
  rw [sum_eq_single_of_mem i (mem_univ _) ?_] at hx
  · exact mul_ne_zero hne hw hx
  intro j _ hj
  by_cases h : w j = 0
  · rw [h,mul_zero]
  have eq := (mul_eq_zero.mp (he j)).resolve_right h
  exact mul_eq_zero.mpr (Or.inl
    ((mul_eq_zero.mp (hi j i hj (eq.trans hi'.symm) u)).resolve_right hne))

theorem coincide (hr : D.mixing.rank = 2) (hu : D.Q u i = 0) (hv : D.Q v i = 0) :
    D.feature.row u = D.feature.row v := by
  obtain ⟨w,hw⟩ := D.column_nonzero i
  have he : D.feature u (i,i) = 0 := by rw [D.diag_entry,hu]; norm_num
  have he' : D.feature v (i,i) = 0 := by rw [D.diag_entry,hv]; norm_num
  have hn : D.feature w (i,i) ≠ 0 := by rw [D.diag_entry]; exact pow_ne_zero _ hw
  have hd : D.feature.row u ≠ D.feature.row w :=
    fun h => hn ((congrFun h (i,i)).symm.trans he)
  obtain ⟨t,ht⟩ := line_through D.feature (Modes.mass V) D.mass_one
    (D.mixing_rank.symm.trans hr) hd v
  have h := ht (i,i)
  rw [he,he',mul_zero,zero_add] at h
  obtain rfl : t=0 := (mul_eq_zero.mp h.symm).resolve_right hn
  exact funext fun k => by simpa [Matrix.row] using (ht k).symm

end A57.Parts
end
