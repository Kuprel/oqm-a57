import A57.Gap
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Two facts about odd order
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

omit [DecidableRel G.Adj] in
theorem choose_part (hb : G.IsBipartite) (hn : Odd (Fintype.card V)) :
    ∃ Y : Finset V, 2*Y.card < Fintype.card V ∧
      ∀ {u v}, G.Adj u v → (u ∈ Y ↔ v ∉ Y) := by
  obtain ⟨s,t,h⟩ := isBipartite_iff_exists_isBipartiteWith.mp hb
  let S := univ.filter (fun v => v ∈ s)
  have edges {u v} (ha : G.Adj u v) : u ∈ S ↔ v ∉ S := by
    simp only [S,mem_filter,mem_univ,true_and]
    rcases h.mem_of_adj ha with ⟨hu,hv⟩|⟨hu,hv⟩
    · exact iff_of_true hu (fun he => Set.disjoint_left.mp h.disjoint he hv)
    · exact iff_of_false (fun he => Set.disjoint_left.mp h.disjoint he hu) (not_not.mpr hv)
  by_cases he : 2*S.card < Fintype.card V
  · exact ⟨S,he,fun ha => edges ha⟩
  refine ⟨Sᶜ,?_,?_⟩
  · rw [card_compl]
    rw [Nat.odd_iff] at hn
    have := card_le_univ S
    omega
  · intro u v e
    simp only [mem_compl,edges e,not_not]

theorem odd_simple (hc : G.Connected) (hr : (timeAverage G).rank = 2)
    (hn : Odd (Fintype.card V)) : (G.adjMatrix ℝ).charpoly.roots.Nodup := by
  by_contra h
  rw [Nat.odd_iff] at hn
  rcases A57.repeated_gap hc hr h with hcycle|hbig
  · obtain ⟨e⟩ := hcycle
    have he := Fintype.card_congr e.toEquiv
    rw [Fintype.card_fin] at he
    omega
  · have := (A57.repeated_order hc hr (by omega) h).1
    omega

end A57.Parts
end
