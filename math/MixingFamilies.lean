import math.MixingSeeds

/-!
# Intrinsic families of labelled graphs

A split diagonalization of the same matrix gives the same unordered set
of rank-one projectors. Consequently two sets produced by the construction
are either identical or disjoint. All adjacency matrices within one such
family commute and give exactly the same average mixing matrix.
-/

set_option autoImplicit false
noncomputable section
namespace SpectralMixing
open Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}

namespace Modes
variable {D F : Modes A}

private theorem nonzero_coordinate (D : Modes A) (i : V) : ∃ u, D.Q u i ≠ 0 := by
  by_contra! h
  have e := congrArg (fun M : Matrix V V ℝ => M i i) D.cols
  simp [Matrix.mul_apply,h] at e

theorem Split.local_proj (h : D.Split) {u i : V} (hu : D.Q u i ≠ 0) (v : V) :
    D.proj (D.energy i) u v = D.Q u i * D.Q v i := by
  rw [proj, sum_eq_single i]
  · intro j hj hji
    rw [(mul_eq_zero.mp (h j i hji (mem_filter.mp hj).2 u)).resolve_right hu, zero_mul]
  · simp

/-- A column is recovered, up to sign, from any row where it is nonzero. -/
theorem Split.match_line (h : D.Split) (g : F.Split) (i : V) :
    ∃ j, D.energy i = F.energy j ∧ ∀ x y, D.Q x i * D.Q y i = F.Q x j * F.Q y j := by
  obtain ⟨u,hu⟩ := nonzero_coordinate D i
  have hex : ∃ j, D.energy i = F.energy j ∧ F.Q u j ≠ 0 := by
    by_contra! hn
    have he := D.proj_independent F (D.energy i) u u
    rw [h.local_proj hu, proj, sum_eq_zero] at he
    · exact mul_ne_zero hu hu he
    · intro j hj
      rw [hn j (mem_filter.mp hj).2.symm, zero_mul]
  obtain ⟨j,hij,hj⟩ := hex
  have same (v : V) : D.Q u i * D.Q v i = F.Q u j * F.Q v j := by
    rw [← h.local_proj hu, D.proj_independent F, hij, g.local_proj hj]
  refine ⟨j,hij,fun x y => mul_left_cancel₀ (mul_ne_zero hu hu) ?_⟩
  calc
    _ = D.Q u i * D.Q x i * (D.Q u i * D.Q y i) := by ring
    _ = F.Q u j * F.Q x j * (F.Q u j * F.Q y j) := by rw [same, same]
    _ = _ := by rw [same]; ring

/-- The rank-one projectors of any two split bases agree up to permutation. -/
theorem Split.unique (h : D.Split) (g : F.Split) :
    ∃ e : Equiv.Perm V, ∀ i, D.energy i = F.energy (e i) ∧
      ∀ x y, D.Q x i * D.Q y i = F.Q x (e i) * F.Q y (e i) := by
  choose f hf using h.match_line g
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    obtain ⟨u,hu⟩ := nonzero_coordinate D i
    have hh : D.energy i = D.energy j := by rw [(hf i).1,hij,(hf j).1]
    have hz := (mul_eq_zero.mp (h i j hne hh u)).resolve_left hu
    have he := (hf i).2 u u
    rw [hij,← (hf j).2 u u,hz,zero_mul] at he
    exact mul_ne_zero hu hu he
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj,rfl⟩), hf⟩

theorem Split.feature_eq (h : D.Split) (u i j : V) :
    D.feature u (i,j) = if i = j then (D.Q u i)^2 else 0 := by
  by_cases he : i = j
  · rw [he,D.diag_entry,if_pos rfl]
  · rw [h.off _ _ _ he, if_neg he]

end Modes

namespace Pattern
variable {P R : Pattern V} {G H : SimpleGraph V}

theorem Valid.mem_outputs (h : P.Valid) (G : SimpleGraph V) [DecidableRel G.Adj] :
    G ∈ h.outputs ↔ ∃ z, P.Allowed z ∧ P.matrix z = G.adjMatrix ℝ := by
  classical
  constructor
  · intro hg
    obtain ⟨s,hs,he⟩ := mem_image.mp hg
    have ok := (mem_filter.mp hs).2
    refine ⟨h.chart.multiplier s,ok.2,?_⟩
    ext u v
    rw [entry,← h.chart.score_eq,SimpleGraph.adjMatrix_apply]
    split
    · next hadj =>
      rw [← he] at hadj
      exact hadj
    · next hadj =>
      rw [← he] at hadj
      exact (ok.1 (u,v)).resolve_right hadj
  · rintro ⟨z,hz,he⟩
    obtain ⟨s,hs,hg⟩ := h.chart.recover h G hz he
    exact mem_image.mpr ⟨s,mem_filter.mpr ⟨mem_univ _,hs⟩,hg⟩

private def Valid.basisFor (h : P.Valid) {z : V → ℝ} (he : P.matrix z = A) : Modes A :=
  ⟨z,P.frame,h.orthogonal,h.rows,he.symm⟩

/-- Within a pattern, even the entire average transition matrix is fixed. -/
theorem Valid.same_mixing (h : P.Valid) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hg : G ∈ h.outputs) (hh : H ∈ h.outputs) :
    averageMixing G = averageMixing H := by
  obtain ⟨z,hz,he⟩ := (h.mem_outputs G).mp hg
  obtain ⟨w,hw,hf⟩ := (h.mem_outputs H).mp hh
  let D := h.basisFor he
  let F := h.basisFor hf
  have hd : D.Split := hz
  have hF : F.Split := hw
  have hfeature : D.feature = F.feature := by
    ext u ⟨i,j⟩
    rw [hd.feature_eq,hF.feature_eq]
    rfl
  unfold averageMixing
  rw [Modes.mixing_independent _ D, Modes.mixing_independent (modes _) F,D.gram,F.gram,hfeature]

theorem Valid.commute (h : P.Valid) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hg : G ∈ h.outputs) (hh : H ∈ h.outputs) :
    Commute (G.adjMatrix ℝ) (H.adjMatrix ℝ) := by
  obtain ⟨z,_,he⟩ := (h.mem_outputs G).mp hg
  obtain ⟨w,_,hf⟩ := (h.mem_outputs H).mp hh
  rw [← he,← hf]
  change P.matrix z * P.matrix w = P.matrix w * P.matrix z
  have mul (x y : V → ℝ) : P.matrix x * P.matrix y =
      P.frame * diagonal (fun i => x i * y i) * P.frameᵀ := by
    unfold matrix
    simp only [Matrix.mul_assoc,← Matrix.mul_assoc P.frameᵀ P.frame,h.orthogonal,Matrix.one_mul,
      ← Matrix.mul_assoc (diagonal x) (diagonal y), diagonal_mul_diagonal]
  rw [mul,mul,show (fun i => z i * w i) = (fun i => w i * z i) from funext fun _ => mul_comm _ _]

theorem Valid.size_bound (h : P.Valid) : h.outputs.card ≤ 2 ^ (Fintype.card V - 2) := by
  classical
  exact card_image_le.trans ((card_filter_le _ _).trans (le_of_eq
    (card_univ.trans (h.chart.seed_count h))))


theorem Valid.shared_lines (h : P.Valid) (r : R.Valid)
    (hg : G ∈ h.outputs) (hr : G ∈ r.outputs) :
    ∃ e : Equiv.Perm V, ∀ u v i, P.label (u,v) i = R.label (u,v) (e i) := by
  classical
  obtain ⟨z,hz,he⟩ := (h.mem_outputs G).mp hg
  obtain ⟨w,hw,hf⟩ := (r.mem_outputs G).mp hr
  obtain ⟨e,proj⟩ := Modes.Split.unique (D := h.basisFor he) (F := r.basisFor hf) hz hw
  exact ⟨e,fun u v i => (proj i).2 u v⟩

private theorem transfer (h : P.Valid) (r : R.Valid) (e : Equiv.Perm V)
    (he : ∀ u v i, P.label (u,v) i = R.label (u,v) (e i)) :
    r.outputs ⊆ h.outputs := by
  classical
  intro G hg
  obtain ⟨z,hz,hg⟩ := (r.mem_outputs G).mp hg
  refine (h.mem_outputs G).mpr ⟨z ∘ e,?_,?_⟩
  · intro i j hne heq u
    have zero (k : V) (hk : R.frame u (e k) = 0) : P.frame u k = 0 := by
      have ee := he u u k
      simp [label,hk] at ee
      exact ee
    rcases mul_eq_zero.mp (hz _ _ (e.injective.ne hne) heq u) with hi|hj
    · rw [zero i hi,zero_mul]
    · rw [zero j hj,mul_zero]
  · rw [← hg]
    ext u v
    rw [entry,entry,dotProduct,dotProduct]
    simpa only [Function.comp_apply,he] using
      Equiv.sum_comp e (fun j => R.label (u,v) j * z j)

/-- The nonempty output families form a partition of all labelled rank-two graphs.
Changing marked vertices, coordinates or column signs cannot split a family. -/
theorem Valid.eq_of_common (h : P.Valid) (r : R.Valid)
    (hg : G ∈ h.outputs) (hr : G ∈ r.outputs) : h.outputs = r.outputs := by
  obtain ⟨e,he⟩ := h.shared_lines r hg hr
  obtain ⟨f,hf⟩ := r.shared_lines h hr hg
  exact Subset.antisymm (transfer r h f hf) (transfer h r e he)

theorem Valid.eq_or_disjoint (h : P.Valid) (r : R.Valid) :
    h.outputs = r.outputs ∨ Disjoint h.outputs r.outputs := by
  by_cases he : h.outputs = r.outputs
  · exact Or.inl he
  · exact Or.inr (Finset.disjoint_left.mpr fun _ hg hr => he (h.eq_of_common r hg hr))

/-- A given labelled rank-two graph lies in exactly one output family. -/
theorem unique_family [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (averageMixing G).rank = 2 ↔ ∃! C : Finset (SimpleGraph V),
      G ∈ C ∧ ∃ (P : Pattern V) (h : P.Valid), h.outputs = C := by
  classical
  rw [← mem_allGraphs G]
  constructor
  · intro hg
    obtain ⟨⟨P,h⟩,_,hp⟩ := mem_biUnion.mp hg
    refine ⟨h.outputs,⟨hp,P,h,rfl⟩,?_⟩
    rintro C ⟨hc,R,r,rfl⟩
    exact r.eq_of_common h hc hp
  · rintro ⟨C,⟨hc,P,h,rfl⟩,_⟩
    exact mem_biUnion.mpr ⟨⟨P,h⟩,mem_univ _,hc⟩

end Pattern
end SpectralMixing
end
