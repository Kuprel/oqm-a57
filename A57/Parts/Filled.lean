import A57.Parts.Short

/-!
# Every vertex of the complement is reached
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

namespace Short
variable {X : Finset V} (H : Short D X)
include H

theorem reached (hy : u ∈ Xᶜ) : u ∈ near G X := by
  by_contra hn
  have ha (v) (e : G.Adj u v) : v ∈ Xᶜ :=
    mem_compl.mpr fun hv => hn (reach hv e.symm)
  by_cases hl : 6 ≤ Fintype.card V
  · obtain ⟨i,hi⟩ := nonintegral H.conn H.split H.rank hl
    have hne : D.energy i ≠ 0 := fun h => hi ⟨0,by simpa using h⟩
    exact hi (local_root (H.visible hy hne) fun v e => H.identical (ha v e) hy i)
  have ht : near G X ⊆ Xᶜ.erase u :=
    fun v hv => mem_erase.mpr ⟨fun e => hn (e ▸ hv),disjoint_near H.independent hv⟩
  have ht' := card_le_card ht
  have hU : G.neighborFinset u ⊆ Xᶜ.erase u := by
    intro v hv
    have he := (G.mem_neighborFinset _ _).mp hv
    exact mem_erase.mpr ⟨he.ne.symm,ha v he⟩
  have hu := card_le_card hU
  have hm := H.many
  have hg := H.gap
  have he : (Xᶜ.erase u).card = Fintype.card V - X.card - 1 := by
    rw [card_erase_of_mem hy,card_compl]
  obtain ⟨v,hv⟩ := card_eq_one.mp (show (near G X).card = 1 by omega)
  have hv' := ht (show v ∈ near G X by simp [hv])
  have sub : X ⊆ G.neighborFinset v := by
    intro x hx
    obtain ⟨z,hz⟩ := degree_pos_iff_nonempty.mp (H.positive x)
    have hz' := reach hx hz
    rw [hv,mem_singleton] at hz'
    subst z
    exact (G.mem_neighborFinset _ _).mpr hz.symm
  have he' : (G.neighborFinset v).card = (G.neighborFinset u).card := by
    rw [G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree,
      H.common (mem_erase.mp hv').2 hy]
  have hX := card_le_card sub
  have e1 := eq_of_subset_of_card_le sub (by omega)
  have e2 := eq_of_subset_of_card_le hU (by omega)
  have e : G.Adj u v := (G.mem_neighborFinset _ _).mp (e2.symm ▸ hv')
  exact mem_compl.mp hy (e1.symm ▸ (G.mem_neighborFinset _ _).mpr e.symm)

theorem all : near G X = Xᶜ :=
  Subset.antisymm (disjoint_near H.independent) (fun _ hu => H.reached hu)

theorem size : X.card = Xᶜ.card+1 := H.gap.trans (by rw [H.all])

theorem number : Fintype.card V = 2*Xᶜ.card+1 := by
  have := H.size
  rw [card_compl] at *
  have := card_le_univ X
  omega

theorem odd : Odd (Fintype.card V) := ⟨Xᶜ.card,H.number⟩

theorem minimum : 2 ≤ Xᶜ.card := by
  have := H.order
  have := H.number
  omega

end Short

end A57.Parts
end
