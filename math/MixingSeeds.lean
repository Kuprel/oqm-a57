import math.MixingPatterns

/-!
# Building a graph from n - 2 bits

Start with the two diagonal labels, then extend to a basis by off-diagonal
pairs meeting a chosen set of vertices. The two marked vertices always
suffice. A vertex of interior height suffices by itself. A Boolean value on
each of the remaining basis pairs now specifies a linear functional on all
labels and thus every edge. The basis is selected before choosing any bits.
-/

set_option autoImplicit false
noncomputable section
namespace SpectralMixing.Pattern
open Matrix Module Submodule Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {P : Pattern V}

/-- The two marked diagonal positions are forced zero. -/
def fixed (P : Pattern V) : Finset (V × V) := {(P.a,P.a), (P.b,P.b)}

def Covers (P : Pattern V) (S : Set V) : Prop :=
  ∀ i, ∃ u ∈ S, P.frame u i ≠ 0

/-- Every free pair touches a center. -/
def choices (P : Pattern V) (S : Set V) : Set (V × V) :=
  ↑P.fixed ∪ {e | e.1 ∈ S ∧ e.1 ≠ e.2}

theorem Valid.two_centers (h : P.Valid) : P.Covers {P.a, P.b} := by
  intro i
  rcases h.cover i with ha|hb
  · exact ⟨P.a,by simp,ha⟩
  · exact ⟨P.b,by simp,hb⟩

theorem Valid.one_center (h : P.Valid) {u : V} (h₁ : 0 < P.height u) (h₂ : P.height u < 1) :
    P.Covers {u} := fun i => ⟨u, rfl, h.interior u h₁ h₂ i⟩

theorem Valid.diag_affine (h : P.Valid) (u : V) :
    P.label (u,u) = (1-P.height u) • P.label (P.a,P.a) + P.height u • P.label (P.b,P.b) := by
  funext i
  simpa only [label, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sq] using h.affine u i

theorem Valid.unit_sum (h : P.Valid) (u : V) : ∑ i, P.label (u,u) i = 1 := by
  have e := congrArg (fun M : Matrix V V ℝ => M u u) h.rows
  simpa [label,Matrix.mul_apply] using e

theorem Valid.fixed_independent (h : P.Valid) : LinearIndepOn ℝ P.label (↑P.fixed) := by
  have hn : (P.a,P.a) ≠ (P.b,P.b) := fun e => h.distinct (congrArg Prod.fst e)
  have ha : P.label (P.a,P.a) ≠ 0 := by
    intro e
    have hh := h.unit_sum P.a
    simp [e] at hh
  rw [fixed, coe_insert, coe_singleton, linearIndepOn_pair_iff _ hn ha]
  intro c e
  have eq := congrArg (fun f : V → ℝ => ∑ i, f i) e
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, h.unit_sum, mul_one] at eq
  rw [eq,one_smul] at e
  obtain ⟨i,hi⟩ := h.diff
  exact hi (by simpa only [label,sq] using congrFun e i)

/-- Orthogonality extracts the ith coordinate from one star whenever the
center has a nonzero ith entry. -/
theorem Valid.star_sum (h : P.Valid) (u i : V) :
    ∑ v, P.frame v i • P.label (u,v) = P.frame u i • Pi.single i (1 : ℝ) := by
  funext j
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply,smul_eq_mul,label]
  calc
    _ = P.frame u j * (P.frameᵀ * P.frame) j i := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine sum_congr rfl fun v _ => ?_
      rw [transpose_apply]
      ring
    _ = _ := by
      rw [h.orthogonal,Matrix.one_apply,Pi.single_apply]
      split
      · next e => rw [e]
      · simp

private theorem single_expansion (x : V → ℝ) : ∑ i, x i • Pi.single i (1 : ℝ) = x := by
  funext j
  simp [Finset.sum_apply, Pi.single_apply]

theorem Valid.star_span (h : P.Valid) {S : Set V} (hc : P.Covers S) :
    span ℝ (P.label '' P.choices S) = ⊤ := by
  let W := span ℝ (P.label '' P.choices S)
  have fixed_mem (e : V × V) (he : e ∈ P.fixed) : P.label e ∈ W :=
    subset_span ⟨e,Or.inl he,rfl⟩
  have star (u : V) (hu : u ∈ S) (v : V) : P.label (u,v) ∈ W := by
    by_cases e : u = v
    · rw [e, h.diag_affine]
      exact W.add_mem (W.smul_mem _ (fixed_mem _ (by simp [fixed])))
        (W.smul_mem _ (fixed_mem _ (by simp [fixed])))
    · exact subset_span ⟨(u,v),Or.inr ⟨hu,e⟩,rfl⟩
  have units (i : V) : Pi.single i (1 : ℝ) ∈ W := by
    obtain ⟨u,hu,hui⟩ := hc i
    have e : P.frame u i • Pi.single i (1 : ℝ) ∈ W := by
      rw [← h.star_sum]
      exact W.sum_mem fun v _ => W.smul_mem _ (star u hu v)
    simpa [smul_smul, hui] using W.smul_mem (P.frame u i)⁻¹ e
  apply top_unique
  intro x _
  rw [← single_expansion x]
  exact W.sum_mem fun i _ => W.smul_mem _ (units i)

/-- A coordinate system for pair labels. -/
structure Chart (P : Pattern V) (B : Finset (V × V)) : Prop where
  marked : P.fixed ⊆ B
  independent : LinearIndepOn ℝ P.label (↑B)
  spans : span ℝ (P.label '' (↑B : Set (V × V))) = ⊤

variable {B : Finset (V × V)}

theorem Valid.choose_chart (h : P.Valid) {S : Set V} (hc : P.Covers S) :
    ∃ B : Finset (V × V), P.Chart B ∧ ↑B ⊆ P.choices S := by
  classical
  have hn : (↑P.fixed : Set (V × V)) ⊆ P.choices S := fun _ he => Or.inl he
  obtain ⟨s,hs,hf,sp,li⟩ := exists_linearIndepOn_extension h.fixed_independent hn
  refine ⟨s.toFinset, ⟨?_,?_,?_⟩,?_⟩
  · exact fun _ e => Set.mem_toFinset.mpr (hf e)
  · rw [Set.coe_toFinset]
    exact li
  · rw [Set.coe_toFinset]
    exact top_unique (by rw [← h.star_span hc]; exact span_le.mpr sp)
  · rwa [Set.coe_toFinset]

def Chart.basis (H : P.Chart B) : Basis (↥B) ℝ (V → ℝ) :=
  Basis.mk H.independent (by
    have he := H.spans
    rw [Set.image_eq_range] at he
    exact he.ge)

theorem Chart.at_pair (H : P.Chart B) (e : ↥B) : H.basis e = P.label e.val :=
  Basis.mk_apply _ _ _

theorem Chart.card (H : P.Chart B) : B.card = Fintype.card V := by
  simpa only [Module.finrank_pi,Fintype.card_coe] using
    (Module.finrank_eq_card_basis H.basis).symm

/-- Exactly n - 2 Boolean positions remain after fixing both diagonal entries. -/
theorem Chart.bit_count (H : P.Chart B) (h : P.Valid) :
    (B \ P.fixed).card = Fintype.card V - 2 := by
  have hn : (P.a,P.a) ≠ (P.b,P.b) := fun e => h.distinct (congrArg Prod.fst e)
  rw [card_sdiff_of_subset H.marked, H.card]
  simp [fixed, hn]

/-- A fixed chart has a Boolean cube of candidate seeds. -/
abbrev Bits (P : Pattern V) (B : Finset (V × V)) := ↥(B \ P.fixed) → Bool

theorem Chart.seed_count (H : P.Chart B) (h : P.Valid) :
    Fintype.card (P.Bits B) = 2 ^ (Fintype.card V - 2) := by
  change Fintype.card (↥(B \ P.fixed) → Bool) = _
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,H.bit_count h]

/-- The marked entries are zero. Every other basis label takes its assigned bit. -/
def values (s : P.Bits B) (x : ↥B) : ℝ :=
  if hx : x.val ∈ B \ P.fixed then if s ⟨x.val,hx⟩ then 1 else 0 else 0

def Chart.score (H : P.Chart B) (s : P.Bits B) : (V → ℝ) →ₗ[ℝ] ℝ :=
  H.basis.constr ℝ (values s)

theorem Chart.score_at (H : P.Chart B) (s : P.Bits B) (x : ↥B) :
    H.score s (P.label x.val) = values s x := by
  rw [← H.at_pair,score,Basis.constr_basis]

theorem Chart.marked_zero (H : P.Chart B) (s : P.Bits B) {e : V × V} (he : e ∈ P.fixed) :
    H.score s (P.label e) = 0 := by
  have he' : e ∉ B \ P.fixed := fun h => (mem_sdiff.mp h).2 he
  exact (H.score_at s ⟨e,H.marked he⟩).trans (by simp [values,he'])

theorem Chart.diag_zero (H : P.Chart B) (h : P.Valid) (s : P.Bits B) (u : V) :
    H.score s (P.label (u,u)) = 0 := by
  rw [h.diag_affine,map_add,map_smul,map_smul,
    H.marked_zero s (by simp [fixed]),H.marked_zero s (by simp [fixed])]
  simp

/-- Read the multipliers from the chosen bits. They are not free parameters. -/
def Chart.multiplier (H : P.Chart B) (s : P.Bits B) (i : V) : ℝ :=
  H.score s (Pi.single i 1)

theorem Chart.score_eq (H : P.Chart B) (s : P.Bits B) (x : V → ℝ) :
    H.score s x = x ⬝ᵥ H.multiplier s := by
  calc
    _ = H.score s (∑ i, x i • Pi.single i (1 : ℝ)) := by rw [single_expansion]
    _ = _ := by simp only [map_sum,map_smul,smul_eq_mul,dotProduct,multiplier]

/-- A Boolean assignment is kept if every label gets a binary score and
overlapping columns receive distinct multipliers. -/
def Chart.Accepts (H : P.Chart B) (s : P.Bits B) : Prop :=
  (∀ e, H.score s (P.label e) = 0 ∨ H.score s (P.label e) = 1) ∧
    P.Allowed (H.multiplier s)

def Chart.graph (H : P.Chart B) (h : P.Valid) (s : P.Bits B) : SimpleGraph V where
  Adj u v := H.score s (P.label (u,v)) = 1
  symm := by
    constructor
    intro u v huv
    have e : P.label (v,u) = P.label (u,v) := funext fun _ => mul_comm _ _
    rwa [e]
  loopless := by
    constructor
    intro v
    rw [H.diag_zero h]
    exact zero_ne_one

theorem Chart.graph_at (H : P.Chart B) (h : P.Valid) (s : P.Bits B) (x : ↥(B \ P.fixed)) :
    (H.graph h s).Adj x.val.1 x.val.2 ↔ s x = true := by
  change H.score s (P.label x.val) = 1 ↔ _
  rw [H.score_at s ⟨x.val,(mem_sdiff.mp x.property).1⟩]
  simp [values,x.property]

theorem Chart.graph_injective (H : P.Chart B) (h : P.Valid) :
    Function.Injective (H.graph h) := by
  intro s t he
  funext e
  apply Bool.eq_iff_iff.mpr
  rw [← H.graph_at h,← H.graph_at h,he]

theorem Chart.sound [Nonempty V] (H : P.Chart B) (h : P.Valid) (s : P.Bits B)
    (hs : H.Accepts s) [DecidableRel (H.graph h s).Adj] :
    (averageMixing (H.graph h s)).rank = 2 := by
  apply pattern_rank _ h hs.2
  ext u v
  rw [entry,← H.score_eq,SimpleGraph.adjMatrix_apply]
  split
  · next he => exact he
  · next he => exact (hs.1 (u,v)).resolve_right he

private def evaluate (z : V → ℝ) : (V → ℝ) →ₗ[ℝ] ℝ where
  toFun x := x ⬝ᵥ z
  map_add' x y := add_dotProduct x y z
  map_smul' r x := smul_dotProduct r x z

/-- Every chart on the pattern recovers the same graph from its own selected bits. -/
theorem Chart.recover (H : P.Chart B) (h : P.Valid) (G : SimpleGraph V) [DecidableRel G.Adj]
    {z : V → ℝ} (hz : P.Allowed z) (hg : P.matrix z = G.adjMatrix ℝ) :
    ∃ s : P.Bits B, H.Accepts s ∧ H.graph h s = G := by
  let s : P.Bits B := fun e => decide (G.Adj e.val.1 e.val.2)
  have same : H.score s = evaluate z := by
    apply H.basis.ext
    intro e
    rw [H.at_pair,H.score_at]
    change values s e = P.label (e.val.1,e.val.2) ⬝ᵥ z
    rw [← entry,hg,SimpleGraph.adjMatrix_apply]
    by_cases hm : e.val ∈ P.fixed
    · have hd : e.val.1 = e.val.2 := by
        simp only [fixed,mem_insert,mem_singleton] at hm
        rcases hm with he|he <;> rw [he]
      simp [values,hm,hd]
    · have hb : e.val ∈ B \ P.fixed := mem_sdiff.mpr ⟨e.property,hm⟩
      simp [values,hb,s]
  have hv (u v : V) : H.score s (P.label (u,v)) = if G.Adj u v then (1 : ℝ) else 0 := by
    rw [same]
    change P.label (u,v) ⬝ᵥ z = _
    rw [← entry,hg,SimpleGraph.adjMatrix_apply]
  refine ⟨s,⟨?_,?_⟩,?_⟩
  · rintro ⟨u,v⟩
    rw [hv]
    split <;> simp
  · have he : H.multiplier s = z := by
      funext i
      rw [multiplier,same]
      change Pi.single i (1 : ℝ) ⬝ᵥ z = z i
      rw [single_dotProduct,one_mul]
    rw [he]
    exact hz
  · apply SimpleGraph.ext
    funext u v
    apply propext
    change H.score s (P.label (u,v)) = 1 ↔ _
    rw [hv]
    simp

/-- One chart per pattern, chosen using only its two marked vertices. -/
def Valid.pairs (h : P.Valid) : Finset (V × V) :=
  Classical.choose (h.choose_chart h.two_centers)

theorem Valid.chart (h : P.Valid) : P.Chart h.pairs :=
  (Classical.choose_spec (h.choose_chart h.two_centers)).1

theorem Valid.star_pairs (h : P.Valid) : ↑h.pairs ⊆ P.choices {P.a,P.b} :=
  (Classical.choose_spec (h.choose_chart h.two_centers)).2

/-- The finite output of a single pattern. -/
def Valid.outputs (h : P.Valid) : Finset (SimpleGraph V) := by
  classical
  exact (univ.filter h.chart.Accepts).image (h.chart.graph h)

/-- The whole construction is defined on a vertex type, without any edge input. -/
def allGraphs (V : Type*) [Fintype V] [DecidableEq V] : Finset (SimpleGraph V) := by
  classical
  exact (univ : Finset {P : Pattern V // P.Valid}).biUnion fun P => P.property.outputs

theorem mem_allGraphs [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G ∈ allGraphs V ↔ (averageMixing G).rank = 2 := by
  classical
  constructor
  · intro hg
    obtain ⟨P,_,hp⟩ := mem_biUnion.mp hg
    obtain ⟨s,hs,he⟩ := mem_image.mp hp
    subst G
    exact P.property.chart.sound P.property s (mem_filter.mp hs).2
  · intro hr
    obtain ⟨P,z,h,hz,hg⟩ := pattern_exists G hr
    obtain ⟨s,hs,he⟩ := h.chart.recover h G hz hg
    exact mem_biUnion.mpr ⟨⟨P,h⟩,mem_univ _,mem_image.mpr ⟨s,mem_filter.mpr
      ⟨mem_univ _,hs⟩,he⟩⟩

end SpectralMixing.Pattern
end
