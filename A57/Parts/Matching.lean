import A57.Parts.Marriage
import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
# A perfect matching for the bipartite graphs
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

omit [DecidableRel G.Adj] [Fintype V] [DecidableEq V] in
theorem match_of_involution {f : V → V} (hi : Function.Involutive f)
    (ha : ∀ u, G.Adj u (f u)) : ∃ M : G.Subgraph, M.IsPerfectMatching := by
  let M : G.Subgraph :=
    { verts := Set.univ
      Adj := fun u v => f u = v
      adj_sub := fun {u v} h => h ▸ ha u
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨fun u v h => by change f u = v at h; rw [← h]; exact hi u⟩ }
  refine ⟨M,Subgraph.isPerfectMatching_iff.mpr fun u => ?_⟩
  exact ⟨f u,rfl,fun v hv => (show f u = v from hv).symm⟩

omit [DecidableRel G.Adj] [Fintype V] [DecidableEq V] in
theorem match_of_perm (hb : G.IsBipartite) {e : Equiv.Perm V}
    (h : ∀ u, G.Adj u (e u)) : ∃ M : G.Subgraph, M.IsPerfectMatching := by
  obtain ⟨s,t,hs⟩ := isBipartite_iff_exists_isBipartiteWith.mp hb
  have flip (u) : u ∈ s ↔ e u ∉ s := by
    rcases hs.mem_of_adj (h u) with ⟨hu,hv⟩|⟨hu,hv⟩
    · exact iff_of_true hu (fun he => Set.disjoint_left.mp hs.disjoint he hv)
    · exact iff_of_false (fun he => Set.disjoint_left.mp hs.disjoint he hu) (not_not.mpr hv)
  let f := fun u => if u ∈ s then e u else e.symm u
  apply match_of_involution (f := f)
  · intro u
    by_cases hu : u ∈ s
    · simp [f,hu,(flip u).mp hu]
    · have he : e.symm u ∈ s := (flip _).mpr (by simpa using hu)
      simp [f,hu,he]
  intro u
  unfold f
  split
  · exact h u
  · simpa using (h (e.symm u)).symm

end A57.Parts
end
