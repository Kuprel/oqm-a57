import math.MixingTables

/-!
# Uniqueness of the integer layer space

The span is an intrinsic parameter of a labelled graph. Its basis, marked
vertices and chosen coordinates may vary freely. The space itself is
determined by any one accepted word.
-/

set_option autoImplicit false
noncomputable section
namespace SpectralMixing.Layers
open Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}

private theorem space_le {D F : Modes A} (hd : D.Split) (hf : F.Split) :
    space D.Q ≤ space F.Q := by
  obtain ⟨e,he⟩ := hf.unique hd
  rintro _ ⟨z,rfl⟩
  refine ⟨z ∘ e,?_⟩
  ext u v
  rw [entry,entry,← Equiv.sum_comp e (fun i => D.Q u i * z i * D.Q v i)]
  refine sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply]
  linear_combination z (e i) * (he i).2 u v

namespace Table
variable {T U : Table V} {G H : SimpleGraph V}

/-- An accepted graph determines the whole space of commuting layers. -/
theorem Valid.intrinsic (h : T.Valid) [DecidableRel G.Adj] (hg : G ∈ h.outputs)
    (D : Modes (G.adjMatrix ℝ)) (hd : D.Split) : T.S = space D.Q := by
  let _ : Nonempty V := ⟨T.a⟩
  obtain ⟨hm,hl⟩ := (h.mem_outputs G).mp hg
  obtain ⟨Q,hq,he⟩ := h.full.frame
  rw [he] at hm hl ⊢
  obtain ⟨z,hz⟩ := hm
  let F : Modes (G.adjMatrix ℝ) := ⟨z,Q,hq,mul_eq_one_comm.mp hq,hz.symm⟩
  have hf := (local_iff F).mp hl
  change space F.Q = space D.Q
  exact le_antisymm (space_le hf hd) (space_le hd hf)

theorem Valid.common_space (h : T.Valid) (k : U.Valid)
    (hg : G ∈ h.outputs) (hk : G ∈ k.outputs) : T.S = U.S := by
  classical
  let _ : Nonempty V := ⟨T.a⟩
  have hr := (mem_allGraphs G).mp (mem_biUnion.mpr ⟨⟨T,h⟩,mem_univ _,hg⟩)
  obtain ⟨D,hd,_⟩ := (modes (adjacency_hermitian G)).exists_split hr
  exact (h.intrinsic hg D hd).trans (k.intrinsic hk D hd).symm

theorem Valid.same_outputs (h : T.Valid) (k : U.Valid) (he : T.S = U.S) :
    h.outputs = k.outputs := by
  classical
  ext G
  rw [h.mem_outputs,k.mem_outputs,he]

theorem Valid.eq_or_disjoint (h : T.Valid) (k : U.Valid) :
    h.outputs = k.outputs ∨ Disjoint h.outputs k.outputs := by
  by_cases he : T.S = U.S
  · exact Or.inl (h.same_outputs k he)
  · exact Or.inr (Finset.disjoint_left.mpr fun _ hg hk => he (h.common_space k hg hk))

theorem Valid.has_pattern (h : T.Valid) (hg : G ∈ h.outputs) :
    ∃ (P : Pattern V) (p : P.Valid), h.outputs = p.outputs := by
  classical
  let _ : Nonempty V := ⟨T.a⟩
  have hr := (mem_allGraphs G).mp (mem_biUnion.mpr ⟨⟨T,h⟩,mem_univ _,hg⟩)
  obtain ⟨P,z,p,hs,he⟩ := pattern_exists G hr
  let D : Modes (G.adjMatrix ℝ) := ⟨z,P.frame,p.orthogonal,p.rows,he.symm⟩
  exact ⟨P,p,equality_of_outputs p h (h.intrinsic hg D hs)⟩

theorem Valid.same_mixing (h : T.Valid) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hg : G ∈ h.outputs) (hh : H ∈ h.outputs) :
    averageMixing G = averageMixing H := by
  obtain ⟨_,p,he⟩ := h.has_pattern hg
  rw [he] at hg hh
  exact p.same_mixing hg hh

theorem Valid.commute (h : T.Valid) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hg : G ∈ h.outputs) (hh : H ∈ h.outputs) :
    Commute (G.adjMatrix ℝ) (H.adjMatrix ℝ) :=
  h.full.commute _ ((h.mem_outputs G).mp hg).1 _ ((h.mem_outputs H).mp hh).1

theorem Valid.graph_injective (h : T.Valid) : Function.Injective h.graph := by
  intro x y he
  have read (w : T.Bits) (e : ↥(T.pairs \ T.fixed)) :
      (h.graph w).Adj e.val.1 e.val.2 ↔ w e = true := by
    change h.complete w e.val.1 e.val.2 = 1 ↔ _
    rw [h.at_pair w ⟨e.val,(mem_sdiff.mp e.property).1⟩]
    simp [assignment,e.property]
  funext e
  apply Bool.eq_iff_iff.mpr
  rw [← read,← read,he]

theorem Valid.size_bound (h : T.Valid) : h.outputs.card ≤ 2 ^ (Fintype.card V - 2) := by
  classical
  exact card_image_le.trans ((card_filter_le _ _).trans (le_of_eq (card_univ.trans h.word_count)))

end Table

/-- The parameter is the span of a finite set of bounded integer layers.
For a labelled graph of rank two, exactly one such parameter produces it. -/
theorem unique_space [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (averageMixing G).rank = 2 ↔ ∃! S : Space V,
      ∃ (T : Table V) (h : T.Valid), T.S = S ∧ G ∈ h.outputs := by
  classical
  rw [← mem_allGraphs G]
  constructor
  · intro hg
    obtain ⟨⟨T,h⟩,_,ht⟩ := mem_biUnion.mp hg
    refine ⟨T.S,⟨T,h,rfl,ht⟩,?_⟩
    rintro S ⟨U,k,rfl,hk⟩
    exact k.common_space h hk ht
  · rintro ⟨_,⟨T,h,_,ht⟩,_⟩
    exact mem_biUnion.mpr ⟨⟨T,h⟩,mem_univ _,ht⟩

end SpectralMixing.Layers
end
