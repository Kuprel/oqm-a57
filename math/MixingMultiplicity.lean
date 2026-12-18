import math.MixingClasses

/-!
# Multiplicity bounds from a single energy block

Independent projections of vertices give independent average states. If the
latter span all average states, each vertex has the state of exactly one
selected representative. No assumption of simple spectrum or connectivity.
-/

set_option autoImplicit false
noncomputable section
namespace SpectralMixing.Modes
open Matrix Finset Module Submodule

variable {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ} (D : Modes A)

section Block
variable {I S : Type*}
  (p : I → V) (B : Module.Basis S ℝ (I → ℝ))

/-- Entry of the compressed tensor after congruence to the basis B. -/
def compressEntry (i j : S) : ((V × V) → ℝ) →ₗ[ℝ] ℝ where
  toFun x := B.coord i fun k => B.coord j fun l => x (p k, p l)
  map_add' x y := by
    change B.coord i (fun k => B.coord j ((fun l => x (p k, p l)) +
      (fun l => y (p k, p l)))) = _
    simp only [map_add]
    exact map_add (B.coord i) (fun k => B.coord j fun l => x (p k, p l))
      (fun k => B.coord j fun l => y (p k, p l))
  map_smul' c x := by
    change B.coord i (fun k => B.coord j (c • (fun l => x (p k, p l)))) = _
    simp only [map_smul]
    exact map_smul (B.coord i) c (fun k => B.coord j fun l => x (p k, p l))

theorem compress_feature (he : ∀ k l, D.energy (p k) = D.energy (p l)) (u : V) (i j : S) :
    compressEntry p B i j (D.feature.row u) =
      B.coord i (fun k => D.Q u (p k)) * B.coord j (fun k => D.Q u (p k)) := by
  change B.coord i (fun k => B.coord j (fun l =>
    if D.energy (p k) = D.energy (p l) then D.Q u (p k) * D.Q u (p l) else 0)) = _
  simp only [if_pos (he _ _)]
  let w : I → ℝ := fun k => D.Q u (p k)
  change B.coord i (fun k => B.coord j (w k • w)) = B.coord i w * B.coord j w
  simp only [map_smul, smul_eq_mul]
  rw [mul_comm]
  have hx : (fun k => w k * B.coord j w) = B.coord j w • w :=
    funext fun k => mul_comm _ _
  rw [hx, map_smul, smul_eq_mul]

theorem full_projections [Fintype I] (hp : Function.Injective p) :
    span ℝ (Set.range fun u => fun k => D.Q u (p k)) = ⊤ := by
  classical
  apply top_unique
  rw [← (Pi.basisFun ℝ I).span_eq]
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  refine (mem_span_range_iff_exists_fun ℝ).mpr ⟨fun u => D.Q u (p i),?_⟩
  ext j
  rw [Pi.basisFun_apply, Pi.single_apply, Finset.sum_apply]
  simp only [Pi.smul_apply,smul_eq_mul]
  by_cases h : j = i
  · subst j
    rw [if_pos rfl, D.norm_sq]
  · rw [if_neg h, D.cross (hp.ne (Ne.symm h))]

variable [Fintype S] [DecidableEq S] {a : S → V}

theorem compress_linear_combination
    (he : ∀ k l, D.energy (p k) = D.energy (p l))
    (hb : ∀ s, (fun k => D.Q (a s) (p k)) = B s)
    (c : S → ℝ) (i j : S) :
    compressEntry p B i j (∑ s, c s • D.feature.row (a s)) = if i = j then c i else 0 := by
  rw [map_sum]
  simp only [map_smul, D.compress_feature p B he, hb, Module.Basis.coord_apply,
    Module.Basis.repr_self_apply,smul_eq_mul]
  rw [sum_eq_single i]
  · split <;> simp_all
  · intro s _ h
    simp [h]
  · simp

theorem independent_states
    (he : ∀ k l, D.energy (p k) = D.energy (p l))
    (hb : ∀ s, (fun k => D.Q (a s) (p k)) = B s) :
    LinearIndependent ℝ (D.feature.row ∘ a) := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro c hc i
  change ∑ s, c s • D.feature.row (a s) = 0 at hc
  have h := D.compress_linear_combination p B he hb c i i
  rwa [hc, map_zero, if_pos rfl,eq_comm] at h

theorem represented_state
    (he : ∀ k l, D.energy (p k) = D.energy (p l))
    (hb : ∀ s, (fun k => D.Q (a s) (p k)) = B s)
    (u : V) (hu : D.feature.row u ∈ span ℝ (Set.range (D.feature.row ∘ a))) :
    ∃ s, D.feature.row u = D.feature.row (a s) := by
  obtain ⟨c,hc⟩ := (mem_span_range_iff_exists_fun ℝ).mp hu
  change ∑ s, c s • D.feature.row (a s) = D.feature.row u at hc
  have total := congrArg (mass V) hc
  simp only [map_sum,map_smul,smul_eq_mul,D.mass_one,mul_one] at total
  obtain ⟨s,_,hs⟩ := exists_ne_zero_of_sum_ne_zero (total ▸ one_ne_zero : ∑ i, c i ≠ 0)
  let d : S → ℝ := fun i => B.coord i (fun k => D.Q u (p k))
  have eq (i j : S) : d i * d j = if i = j then c i else 0 := by
    have h := D.compress_linear_combination p B he hb c i j
    rw [hc,D.compress_feature p B he] at h
    exact h
  have diag (i : S) : d i * d i = c i := by simpa using eq i i
  have hs' : d s ≠ 0 := by
    intro h
    exact hs (by rw [← diag, h,zero_mul])
  have hz (i : S) (_ : i ∈ univ) (hi : i ≠ s) : c i = 0 := by
    have hp := eq i s
    rw [if_neg hi] at hp
    rw [← diag, (mul_eq_zero.mp hp).resolve_right hs',zero_mul]
  rw [sum_eq_single s hz (by simp)] at total
  refine ⟨s, ?_⟩
  rw [← hc,sum_eq_single s, total,one_smul]
  · intro i hi h
    rw [hz i hi h,zero_smul]
  · simp

end Block

/-- Multiplicity is a lower bound, with equality iff there are exactly that
many strong cospectrality classes, presented by a full set of representatives. -/
theorem multiplicity [Nonempty V] (r : ℝ) :
    A.charpoly.rootMultiplicity r ≤ D.mixing.rank ∧
    (D.mixing.rank = A.charpoly.rootMultiplicity r ↔
      ∃ a : Fin (A.charpoly.rootMultiplicity r) → V,
        (∀ i j, WalkSwap A (a i) (a j) ↔ i = j) ∧ ∀ u, ∃ i, WalkSwap A u (a i)) := by
  classical
  let I := univ.filter (fun k => D.energy k = r)
  let p : ↥I → V := Subtype.val
  have he (i j : I) : D.energy (p i) = D.energy (p j) :=
    (mem_filter.mp i.property).2.trans (mem_filter.mp j.property).2.symm
  let v : V → I → ℝ := fun u k => D.Q u (p k)
  obtain ⟨S,a,ha,hspan,hli⟩ := exists_linearIndependent' ℝ v
  let _ := Fintype.ofInjective a ha
  have htop : ⊤ ≤ span ℝ (Set.range (v ∘ a)) := by
    rw [hspan]
    exact (D.full_projections p Subtype.val_injective).ge
  let B := Module.Basis.mk hli htop
  have hb (s : S) : (fun k => D.Q (a s) (p k)) = B s :=
    (Module.Basis.mk_apply hli htop s).symm
  have hcard : Fintype.card S = A.charpoly.rootMultiplicity r := by
    rw [← finrank_eq_card_basis B, finrank_pi, D.root_count,Fintype.card_coe]
  have hi := D.independent_states p B he hb
  have hsub := span_mono (R := ℝ) (Set.range_comp_subset_range a D.feature.row)
  have hdim := finrank_span_eq_card hi
  rw [hcard] at hdim
  rw [D.mixing_rank,rank_eq_finrank_span_row]
  have lb := (hdim.symm.le.trans (finrank_mono hsub))
  refine ⟨lb, ?_, ?_⟩
  · intro eq
    have hs := Submodule.eq_of_le_of_finrank_eq hsub (hdim.trans eq.symm)
    let e := (Fintype.equivFinOfCardEq hcard).symm
    refine ⟨a ∘ e,fun i j => ?_,fun u => ?_⟩
    · rw [D.swap_iff]
      exact (hi.injective.comp e.injective).eq_iff
    · have hu : D.feature.row u ∈ span ℝ (Set.range (D.feature.row ∘ a)) := by
        rw [hs]
        exact subset_span (Set.mem_range_self u)
      obtain ⟨s,h⟩ := D.represented_state p B he hb u hu
      refine ⟨e.symm s,(D.swap_iff _ _).mpr ?_⟩
      simpa [Function.comp] using h
  · rintro ⟨b,_,hall⟩
    have hle : Set.range D.feature.row ⊆ Set.range (D.feature.row ∘ b) := by
      rintro _ ⟨u,rfl⟩
      obtain ⟨i,hi⟩ := hall u
      exact ⟨i, ((D.swap_iff _ _).mp hi).symm⟩
    refine le_antisymm ((finrank_mono (span_mono hle)).trans ?_) lb
    have hd := finrank_range_le_card (R := ℝ) (D.feature.row ∘ b)
    rw [Fintype.card_fin] at hd
    exact hd

end SpectralMixing.Modes
end
