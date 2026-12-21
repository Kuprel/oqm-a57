import A57.Parts.Color
import A57.Consequences

/-!
# At order three a connected bipartite graph is a tree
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

theorem three_tree (hc : G.Connected) (hb : G.IsBipartite) (hn : Fintype.card V = 3) :
    G.IsTree := by
  have odd : Odd (Fintype.card V) := by rw [hn]; decide
  obtain ⟨S,hs,he⟩ := choose_part hb odd
  have h : G.IsBipartiteWith (S : Set V) (Sᶜ : Finset V) := by
    refine ⟨Set.disjoint_left.mpr (fun _ hx hy => mem_compl.mp hy hx),?_⟩
    intro x y e
    by_cases hx : x ∈ S
    · exact Or.inl ⟨hx,mem_compl.mpr ((he e).mp hx)⟩
    · exact Or.inr ⟨mem_compl.mpr hx,(he e.symm).mpr hx⟩
  have h1 : G.edgeFinset.card ≤ 2 := by
    rw [← isBipartiteWith_sum_degrees_eq_card_edges h]
    by_cases hS : S = ∅
    · simp [hS]
    have hs1 : S.card = 1 := by
      have h0 := card_pos.mpr (nonempty_iff_ne_empty.mpr hS)
      omega
    have h2 : (Sᶜ : Finset V).card = 2 := by rw [card_compl,hn,hs1]
    apply le_trans (sum_le_sum (fun v hv => isBipartiteWith_degree_le h hv))
    simp [hs1,h2]
  refine isTree_iff_connected_and_card.mpr
    ⟨hc,le_antisymm ?_ hc.card_vert_le_card_edgeSet_add_one⟩
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,card_edgeSet,hn]
  omega

theorem three_path (hc : G.Connected) (hb : G.IsBipartite) (hn : Fintype.card V = 3)
    (hr : (timeAverage G).rank = 2) : Nonempty (G ≃g pathGraph 3) := by
  rw [timeAverage_eq] at hr
  apply ((A57.rank_two_trees G (three_tree hc hb hn)).mp hr).resolve_right
  rintro ⟨e⟩
  have he := Fintype.card_congr e.toEquiv
  rw [Fintype.card_fin] at he
  omega

end A57.Parts
end
