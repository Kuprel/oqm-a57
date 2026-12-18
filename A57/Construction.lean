import math.MixingCodes

/-!
# A construction for the connected rank-two graphs

Both generators take only a finite vertex type. The first uses signed
orthogonal patterns. The second uses bounded integer layers and linear
systems. Each construction uses exactly n - 2 bit positions per table.
The integer construction fixes connectivity and rational linear rules
before assigning the bits.
-/

set_option autoImplicit false
noncomputable section
namespace A57
open SpectralMixing

/-- All connected outputs of the finite pattern construction on V. -/
def connectedOutputs (V : Type*) [Fintype V] [DecidableEq V] : Finset (SimpleGraph V) := by
  classical
  exact (Pattern.allGraphs V).filter SimpleGraph.Connected

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Both directions, including the empty type, with no spectral assumptions. -/
theorem connected_rank_two :
    G ∈ connectedOutputs V ↔ G.Connected ∧ (averageMixing G).rank = 2 := by
  classical
  rw [connectedOutputs, Finset.mem_filter]
  constructor
  · rintro ⟨h,hc⟩
    let _ := hc.nonempty
    exact ⟨hc,(Pattern.mem_allGraphs G).mp h⟩
  · rintro ⟨hc,h⟩
    let _ := hc.nonempty
    exact ⟨(Pattern.mem_allGraphs G).mpr h,hc⟩

/-- Use pair coverage on the layers, then rational sums on the words.
The conversion to rules uses classical choice. -/
def integerOutputs (V : Type*) [Fintype V] [DecidableEq V] : Finset (SimpleGraph V) :=
  Layers.coveredOutputs V

theorem integer_classification :
    G ∈ integerOutputs V ↔ G.Connected ∧ (averageMixing G).rank = 2 :=
  Layers.mem_coveredOutputs G

/-- The same rational rules apply to all words of a table. -/
theorem linear_words {T : Layers.Table V} (h : T.Valid) :
    ∃ R : Layers.Table.Rules T, h.Realizes R :=
  h.rational_rules

omit [DecidableRel G.Adj] in
/-- All words accepted for this space have the same connected components. -/
theorem components {T : Layers.Table V} (h : T.Valid) (hg : G ∈ h.outputs) (u v : V) :
    G.Reachable u v ↔ ∃ B ∈ T.S, B u v ≠ 0 :=
  h.reachable_iff hg u v

/-- One intrinsic layer space per labelled graph. Markings may vary. -/
theorem unique_layer_space :
    G.Connected ∧ (averageMixing G).rank = 2 ↔
      G.Connected ∧ ∃! S : Layers.Space V,
        ∃ (T : Layers.Table V) (h : T.Valid), T.S = S ∧ G ∈ h.outputs := by
  constructor
  · rintro ⟨hc,hr⟩
    let _ := hc.nonempty
    exact ⟨hc,(Layers.unique_space G).mp hr⟩
  · rintro ⟨hc,h⟩
    let _ := hc.nonempty
    exact ⟨hc,(Layers.unique_space G).mpr h⟩

/-- Recover the intrinsic parameter by linear equations on the matrix entries. -/
theorem recover_layers {T : Layers.Table V} (h : T.Valid) (hg : G ∈ h.outputs)
    (M : Matrix V V ℝ) :
    M ∈ T.S ↔ Commute (G.adjMatrix ℝ) M ∧
      ∀ u, ∃ c : ℕ → ℝ, ∀ v, Layers.combine (G.adjMatrix ℝ) c v u = M v u :=
  h.recover hg M

end A57
end
