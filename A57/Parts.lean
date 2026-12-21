import A57.Parts.Three
import A57.Parts.Matching

/-!
# A spanning permutation at rank two and the bipartite case
-/
set_option autoImplicit false
namespace A57
open SpectralMixing SimpleGraph Finset Matrix
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

theorem odd_simple (hc : G.Connected) (hr : (timeAverage G).rank = 2)
    (hn : Odd (Fintype.card V)) : (G.adjMatrix ℝ).charpoly.roots.Nodup :=
  Parts.odd_simple hc hr hn

theorem nonintegral_root (hc : G.Connected) (hr : (timeAverage G).rank = 2)
    (hn : 6 ≤ Fintype.card V) :
    ∃ r ∈ _root_.spectrum ℝ (G.adjMatrix ℝ), ¬ ∃ z : ℤ, r = (z : ℝ) := by
  let _ := hc.nonempty
  rw [timeAverage_eq] at hr
  obtain ⟨D,hs,hd⟩ := (modes (adjacency_hermitian G)).exists_split hr
  obtain ⟨i,hi⟩ := Parts.nonintegral hc hs hd hn
  refine ⟨D.energy i,?_,hi⟩
  rw [mem_spectrum_iff_isRoot_charpoly,← Polynomial.mem_roots
    (G.adjMatrix ℝ).charpoly_monic.ne_zero,D.roots_modes]
  exact Multiset.mem_map.mpr ⟨i,mem_univ _,rfl⟩

theorem neighbor_bound (hc : G.Connected) (hr : (timeAverage G).rank = 2)
    (hn : 4 ≤ Fintype.card V) (S : Finset V) :
    S.card ≤ (S.biUnion (fun u => G.neighborFinset u)).card :=
  Parts.marriage hc hr hn S

theorem spanning_permutation (hc : G.Connected) (hr : (timeAverage G).rank = 2)
    (hn : 4 ≤ Fintype.card V) :
    ∃ e : Equiv.Perm V, ∀ u, G.Adj u (e u) :=
  Parts.cover (Parts.marriage hc hr hn)

theorem independent_bound (hc : G.Connected) (hr : (timeAverage G).rank = 2)
    (hn : 4 ≤ Fintype.card V) (X : Finset V) (hi : G.IsIndepSet X) :
    2*X.card ≤ Fintype.card V := Parts.bound hc hr hn hi

theorem odd_cover (hc : G.Connected) (hr : (timeAverage G).rank = 2)
    (hn : 4 ≤ Fintype.card V) (ho : Odd (Fintype.card V)) :
    (∃ e : Equiv.Perm V, ∀ u, G.Adj u (e u)) ∧
    ∀ X : Finset V, G.IsIndepSet X → 2*X.card < Fintype.card V := by
  refine ⟨spanning_permutation hc hr hn,fun X hi => ?_⟩
  have := independent_bound hc hr hn X hi
  rw [Nat.odd_iff] at ho
  omega

theorem bipartite_matching (hc : G.Connected) (hr : (timeAverage G).rank = 2)
    (hn : 4 ≤ Fintype.card V) (hb : G.IsBipartite) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  obtain ⟨e,he⟩ := spanning_permutation hc hr hn
  exact Parts.match_of_perm hb he

theorem bipartite_odd (hc : G.Connected) (hb : G.IsBipartite) (hn : Odd (Fintype.card V)) :
    (timeAverage G).rank = 2 ↔ Nonempty (G ≃g pathGraph 3) := by
  constructor
  · intro hr
    by_cases h : 4 ≤ Fintype.card V
    · obtain ⟨M,hM⟩ := bipartite_matching hc hr h hb
      exact (Nat.not_even_iff_odd.mpr hn hM.even_card).elim
    have hl : 2 ≤ Fintype.card V := hr ▸ (timeAverage G).rank_le_card_width
    rw [Nat.odd_iff] at hn
    exact Parts.three_path hc hb (by omega) hr
  · intro he
    have ht : Fintype.card V = 3 := (Fintype.card_congr he.some.toEquiv).trans
      (Fintype.card_fin _)
    rw [timeAverage_eq]
    exact (rank_two_trees G (Parts.three_tree hc hb ht)).mpr (Or.inl he)

end A57
