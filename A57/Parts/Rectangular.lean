import A57.Parts.Scatter
import A57.Parts.Support

/-!
# Extending a vector in a rectangular kernel by zeros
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

open Module

variable {X : Finset V}

theorem extend (h : (near G X).card < X.card) :
    ∃ x : V → ℝ, x ≠ 0 ∧ G.adjMatrix ℝ *ᵥ x = 0 ∧ ∀ u ∈ Xᶜ, x u = 0 := by
  let M : Matrix ↥(near G X) ↥X ℝ := (G.adjMatrix ℝ).submatrix Subtype.val Subtype.val
  have hd : finrank ℝ (↥(near G X) → ℝ) < finrank ℝ (↥X → ℝ) := by
    simpa only [Module.finrank_pi,Fintype.card_coe] using h
  obtain ⟨w,hw,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := M.mulVecLin) hd)
  change M *ᵥ w = 0 at hw
  let x : V → ℝ := fun u => if hu : u ∈ X then w ⟨u,hu⟩ else 0
  have he (u : ↥X) : x u = w u := by simp [x,u.property]
  have hz (u : V) (hu : u ∉ X) : x u = 0 := by simp [x,hu]
  refine ⟨x,?_,?_,fun u hu => hz u (mem_compl.mp hu)⟩
  · intro eq
    exact hn (funext fun u => (he u).symm.trans (congrFun eq u))
  funext v
  change (∑ u, G.adjMatrix ℝ v u * x u) = 0
  rw [← Fintype.sum_subset (s := X) (fun u hne =>
    by_contra fun h => hne (by rw [hz _ h,mul_zero]))]
  by_cases hv : v ∈ near G X
  · rw [sum_subtype X (fun u => Iff.rfl)]
    simp only [he]
    exact congrFun hw ⟨v,hv⟩
  · exact sum_eq_zero fun u hu => by
      rw [adjMatrix_apply,if_neg (fun e => hv (reach hu e.symm)),zero_mul]

theorem supported (hi : D.Split) (h : (near G X).card < X.card) :
    ∃ i, D.energy i = 0 ∧ ∀ u ∈ Xᶜ, D.Q u i = 0 := by
  obtain ⟨x,hn,hz,he⟩ := extend h
  obtain ⟨i,hi',hc⟩ := select hi hn hz
  exact ⟨i,hi',fun u hu => hc u (he u hu)⟩

theorem deficit (hs : D.Split) (hr : D.mixing.rank = 2)
    (hy : Xᶜ.Nonempty) : X.card ≤ (near G X).card + 1 := by
  obtain ⟨y,hy⟩ := hy
  by_contra! hh
  obtain ⟨i,hi,he⟩ := supported hs (show (near G X).card < X.card by omega)
  obtain ⟨x,hx⟩ := D.column_nonzero i
  have hx' : x ∈ X := by_contra fun h => hx (he x (mem_compl.mpr h))
  have sub : near G (X.erase x) ⊆ near G X := by
    intro v hv
    obtain ⟨u,hu,e⟩ := mem_biUnion.mp hv
    exact mem_biUnion.mpr ⟨u,(mem_erase.mp hu).2,e⟩
  have hl := card_le_card sub
  obtain ⟨j,hj,hf⟩ := supported hs (show (near G (X.erase x)).card < (X.erase x).card by
    rw [card_erase_of_mem hx']; omega)
  have hne : i ≠ j := fun h => hx (h.symm ▸ hf x (mem_compl.mpr (notMem_erase _ _)))
  let _ : Nonempty V := ⟨x⟩
  have hy' : y ∈ (X.erase x)ᶜ := mem_compl.mpr fun h =>
    mem_compl.mp hy (mem_erase.mp h).2
  exact ((hs.cover_sides hr hne (hi.trans hj.symm) y).resolve_left
    (not_not.mpr (he y hy))) (hf y hy')

theorem outside (hi : D.Split) (hr : D.mixing.rank = 2)
    (h : (near G X).card < X.card) (hu : u ∈ Xᶜ) (hv : v ∈ Xᶜ) :
    D.feature.row u = D.feature.row v := by
  obtain ⟨_,_,he⟩ := supported hi h
  exact coincide hr (he u hu) (he v hv)

end A57.Parts
end
