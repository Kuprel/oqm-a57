import A57.Lift.Contrast

/-!
# Two eigenvectors on the same affine line of squares
-/
set_option autoImplicit false
noncomputable section
namespace A57.Lift
open Finset Matrix
open scoped Classical

open SpectralMixing IsLocalRing A57.Parity
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {R : ValuationSubring ℝ} {D : Modes (G.adjMatrix ℝ)}

variable [CharP (ResidueField R) 2] (T : Chart R D) {i j k l : V}

omit [CharP (ResidueField R) 2] in
theorem affine (hr : D.mixing.rank = 2) {a b : V} (hd : D.feature.row a ≠ D.feature.row b)
    (u : V) :
    ∃ t : ℝ, ∀ i, R.subtype (T.q u i)^2 - R.subtype (T.q a i)^2 =
      t*(R.subtype (T.q b i)^2 - R.subtype (T.q a i)^2) := by
  obtain ⟨t,ht⟩ := line_through D.feature (Modes.mass V) D.mass_one
    (D.mixing_rank.symm.trans hr) hd u
  refine ⟨t,fun i => ?_⟩
  have h := ht (i,i)
  simp only [D.diag_entry,← T.spec,mul_pow] at h
  apply mul_right_cancel₀ (pow_ne_zero 2 (T.nz i))
  linear_combination h

theorem alternatives (hr : D.mixing.rank = 2) (i j : V) :
    Linked (T.q.col i) (T.q.col j) ∨ ContainsOne (T.q.col i) (T.q.col j) := by
  let f := fun u k => R.subtype (T.q u k)^2
  by_cases h : ∀ u v, f u i = f v i
  · exact both (g := 0) (T.unit i) (T.unit j) fun u v => by
      change f u i - f v i = _
      rw [h u v,sub_self,zero_mul]
  push Not at h
  obtain ⟨a,b,h⟩ := h
  have hd : D.feature.row a ≠ D.feature.row b := by
    intro he
    have hh : D.feature a (i,i) = D.feature b (i,i) := congrFun he (i,i)
    rw [D.diag_entry,D.diag_entry,← T.spec,← T.spec,mul_pow,mul_pow] at hh
    exact h (mul_right_cancel₀ (pow_ne_zero 2 (T.nz i)) hh)
  let g := (f b j - f a j)/(f b i-f a i)
  have hn := sub_ne_zero.mpr h.symm
  have he (u) : f u j - f a j = g*(f u i - f a i) := by
    obtain ⟨t,ht⟩ := affine T hr hd u
    change ∀ k, f u k-f a k=t*(f b k-f a k) at ht
    rw [ht j,ht i]
    unfold g
    field_simp
  have hl : Linked (T.q.col j) (T.q.col i) ∨ ContainsOne (T.q.col j) (T.q.col i) :=
    both (g := g) (T.unit j) (T.unit i) fun u v => by
      change f u j-f v j=g*(f u i-f v i)
      linear_combination he u - he v
  exact hl.imp Linked.symm ContainsOne.symm

end A57.Lift
end
