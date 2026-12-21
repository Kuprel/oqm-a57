import A57.Gap.Cycle

/-!
# A lower bound beyond the four-cycle

For a connected graph with continuous-time average of rank two and a
repeated adjacency eigenvalue, either the graph is isomorphic to C₄ or
it has at least 128 vertices. At the lower endpoint the two classes
would both have size 64. Existence at 128 is not asserted.
-/
set_option autoImplicit false
noncomputable section
namespace A57
open SpectralMixing Finset SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (hc : G.Connected) (hr : (timeAverage G).rank = 2)
  (ht : ¬ (G.adjMatrix ℝ).charpoly.roots.Nodup)
include hc hr ht

theorem repeated_modes :
    ∃ D : Modes (G.adjMatrix ℝ), Nonempty (Signs.Sides D) ∧ Signs.Repeats D := by
  let _ := hc.nonempty
  have h := Signs.repeated hc hr ht
  rw [timeAverage_eq] at hr
  obtain ⟨D,hs,hd⟩ := (modes (adjacency_hermitian G)).exists_split hr
  rw [Signs.actual D] at h
  refine ⟨D,Signs.sides hs hd h,?_⟩
  by_contra hn
  apply ht
  rw [D.roots_modes,Multiset.nodup_map_iff_inj_on univ.nodup]
  exact fun i _ j _ hij => by_contra fun hne => hn ⟨i,j,hne,hij⟩

theorem repeated_gap : Nonempty (G ≃g cycleGraph 4) ∨ 128 ≤ Fintype.card V := by
  obtain ⟨D,⟨S⟩,h⟩ := repeated_modes hc hr ht
  exact (S.lower hc h).imp_left (S.small_cycle hc h)

theorem repeated_endpoint (hn : Fintype.card V = 128) (v : V) :
    (univ.filter (fun u => (timeAverage G).row u = (timeAverage G).row v)).card = 64 := by
  obtain ⟨D,⟨S⟩,h⟩ := repeated_modes hc hr ht
  obtain ⟨i,hp⟩ := D.connected_column hc
  have e : S.size false = S.size true := by
    by_contra he
    exact S.unequal_gap hp h he (Or.inr (by omega)) hn.le
  rw [Signs.actual D]
  simp only [← S.same]
  change S.size (S.side v) = 64
  have he := S.sizes
  cases S.side v <;> omega

end A57
end
