import A57.Parts.Impossible

/-!
# A spanning permutation supported by edges from order four onwards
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

theorem marriage (hc : G.Connected) (hr : (timeAverage G).rank = 2)
    (hn : 4 ≤ Fintype.card V) (S : Finset V) :
    S.card ≤ (near G S).card := by
  by_contra! hh
  obtain ⟨X,hi,hx⟩ := reduce hh
  let _ := hc.nonempty
  rw [timeAverage_eq] at hr
  obtain ⟨D,hs,hd⟩ := (modes (adjacency_hermitian G)).exists_split hr
  exact (show Short D X from ⟨hs,hd,hc,hn,hi,hx⟩).impossible

theorem bound (hc : G.Connected) (hr : (timeAverage G).rank = 2)
    (hn : 4 ≤ Fintype.card V) {X : Finset V} (hi : G.IsIndepSet X) :
    2*X.card ≤ Fintype.card V := by
  have hh := (marriage hc hr hn X).trans (card_le_card (disjoint_near hi))
  rw [card_compl] at hh
  have := card_le_univ X
  omega

end A57.Parts
end
