import math.MixingAverage
import math.MixingBasis

/-!
# From spectral coordinates to the continuous-time average

The constructions use different eigenbases. The limit and its uniqueness
are the same for all of them, including graphs with repeated eigenvalues.
-/
set_option autoImplicit false
noncomputable section
namespace A57
open SpectralMixing Filter Topology Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem continuous_time_limit (u v : V) :
    Tendsto (fun T : ℝ => T⁻¹ * ∫ t in 0..T,
      Complex.normSq (NormedSpace.exp (((t : ℂ) * Complex.I) • G.adjMatrix ℂ) u v))
      atTop (𝓝 (averageMixing G u v)) :=
  meanWalk_tendsto G u v

theorem timeAverage_modes (D : Modes (G.adjMatrix ℝ)) : timeAverage G = D.mixing := by
  rw [timeAverage_eq,averageMixing,Modes.mixing_independent _ D]

/-- Any property of the time average can be stated directly for the limit. -/
theorem walk_property (P : Matrix V V ℝ → Prop) :
    P (timeAverage G) ↔
      ∃! M : Matrix V V ℝ, (∀ u v, Tendsto (fun T : ℝ =>
        (∫ t in 0..T, ‖NormedSpace.exp (((t : ℂ) * Complex.I) • G.adjMatrix ℂ) u v‖ ^ 2) / T)
        atTop (𝓝 (M u v))) ∧ P M := by
  rw [timeAverage_eq]
  have hl (u v : V) : Tendsto (fun T : ℝ =>
      (∫ t in 0..T, ‖NormedSpace.exp (((t : ℂ) * Complex.I) • G.adjMatrix ℂ) u v‖ ^ 2) / T)
      atTop (𝓝 (averageMixing G u v)) := by
    simpa only [Complex.normSq_eq_norm_sq, div_eq_inv_mul] using continuous_time_limit G u v
  constructor
  · intro h
    refine ⟨averageMixing G, ⟨hl,h⟩, ?_⟩
    rintro M ⟨hm,_⟩
    ext u v
    exact tendsto_nhds_unique (hm u v) (hl u v)
  · rintro ⟨M,⟨hm,hP⟩,_⟩
    have he : averageMixing G = M := by
      ext u v
      exact tendsto_nhds_unique (hl u v) (hm u v)
    exact he.symm ▸ hP

/-- Entrywise convergence and the rank can be read without a chosen limit. -/
theorem walk_rank_iff (r : ℕ) :
    (timeAverage G).rank = r ↔
      ∃! M : Matrix V V ℝ, (∀ u v, Tendsto (fun T : ℝ =>
        (∫ t in 0..T, ‖NormedSpace.exp (((t : ℂ) * Complex.I) • G.adjMatrix ℂ) u v‖ ^ 2) / T)
        atTop (𝓝 (M u v))) ∧ M.rank = r :=
  walk_property G (fun M => M.rank = r)

/-- When the row determines exactly the layer, each state occurs once
for every label. This applies to two, four or arbitrarily many layers. -/
theorem layer_size {X I Y : Type*} [Fintype X] [Fintype I]
    (row : X × I → Y) (same : ∀ x y, row x = row y ↔ x.2 = y.2) (u : X × I) :
    (univ.filter fun v => row v = row u).card = Fintype.card X := by
  let f : X ↪ X × I := ⟨fun x => (x,u.2),fun _ _ h => congrArg Prod.fst h⟩
  have he : (univ.filter fun v => row v = row u) = univ.map f := by
    ext v
    rw [mem_filter,Finset.mem_map,same]
    simp only [mem_univ,true_and]
    constructor
    · exact fun h => ⟨v.1,Prod.ext rfl h.symm⟩
    · rintro ⟨x,rfl⟩
      rfl
  rw [he,card_map,card_univ]

end A57
end
