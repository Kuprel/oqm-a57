import math.MixingIntegers

/-!
# Generating rank-two graphs from integer tables

Each choice starts with integer layers and two vertices. Check the two-step
balance equations (commutation), the loop conditions and an invertible
coordinate restriction. Set the two marked loops to zero and choose one bit
on each of the other n-2 coordinates. Linear completion and local column
spans determine which words to keep. The input contains no graph, eigenvalue,
orthogonal matrix or mixing-rank predicate.
-/

set_option autoImplicit false
noncomputable section
namespace SpectralMixing.Layers
open Matrix Module Finset

/-- All spans of subsets of the finite integer palette. -/
def spaces (V : Type*) [Fintype V] [DecidableEq V] : Finset (Space V) := by
  classical
  exact (palette V).powerset.image fun L : Finset (Matrix V V ℝ) => Submodule.span ℝ (↑L : Set (Matrix V V ℝ))

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem mem_spaces {S : Space V} (h : integralPart S = S) : S ∈ spaces V := by
  classical
  refine mem_image.mpr ⟨(palette V).filter (· ∈ S),mem_powerset.mpr (filter_subset _ _),?_⟩
  rw [coe_filter]
  exact h

/-- A candidate table includes the coordinate positions, before assigning any bits. -/
structure Table (V : Type*) [Fintype V] [DecidableEq V] where
  layers : ↥(spaces V)
  a : V
  b : V
  pairs : Finset (V × V)

namespace Table

instance : Fintype (Table V) :=
  Fintype.ofInjective (fun T : Table V => (T.layers,T.a,T.b,T.pairs)) (by
    intro X Y
    cases X
    cases Y
    simp)

variable (T : Table V)

def S : Space V := T.layers

def fixed : Finset (V × V) := {(T.a,T.a),(T.b,T.b)}

abbrev Bits := ↥(T.pairs \ T.fixed) → Bool

def restrict : T.S →ₗ[ℝ] (↥T.pairs → ℝ) where
  toFun M e := M.val e.val.1 e.val.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- All of these constraints can be checked over the rationals. -/
structure Valid : Prop where
  full : Full T.S
  loops : Loops T.S T.a T.b
  marked : T.fixed ⊆ T.pairs
  stars : ∀ e ∈ T.pairs \ T.fixed, (e.1 = T.a ∨ e.1 = T.b) ∧ e.1 ≠ e.2
  size : T.pairs.card = Fintype.card V
  independent : Function.Injective T.restrict

def assignment (w : T.Bits) (e : ↥T.pairs) : ℝ :=
  if he : e.val ∈ T.pairs \ T.fixed then if w ⟨e.val,he⟩ then 1 else 0 else 0

variable {T}

theorem Valid.word_count (h : T.Valid) :
    Fintype.card T.Bits = 2 ^ (Fintype.card V - 2) := by
  obtain ⟨M,_,hne⟩ := h.loops.1
  have hab : T.a ≠ T.b := fun he => hne (by rw [he])
  change Fintype.card (↥(T.pairs \ T.fixed) → Bool) = _
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,card_sdiff_of_subset h.marked,h.size]
  simp [fixed,hab]

def Valid.coordinates (h : T.Valid) : T.S ≃ₗ[ℝ] (↥T.pairs → ℝ) :=
  LinearEquiv.ofBijective T.restrict ⟨h.independent,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [h.full.dimension,finrank_pi,Fintype.card_coe,h.size])).mp h.independent⟩

/-- Solve one square linear system with two zeros and n-2 supplied bits. -/
def Valid.complete (h : T.Valid) (w : T.Bits) : Matrix V V ℝ :=
  (h.coordinates.symm (T.assignment w)).val

theorem Valid.in_space (h : T.Valid) (w : T.Bits) : h.complete w ∈ T.S :=
  (h.coordinates.symm (T.assignment w)).property

theorem Valid.at_pair (h : T.Valid) (w : T.Bits) (e : ↥T.pairs) :
    h.complete w e.val.1 e.val.2 = T.assignment w e :=
  congrFun (h.coordinates.apply_symm_apply (T.assignment w)) e

theorem Valid.diag_zero (h : T.Valid) (w : T.Bits) (v : V) : h.complete w v v = 0 := by
  have zero (e : V × V) (he : e ∈ T.fixed) : h.complete w e.1 e.2 = 0 := by
    have hn : e ∉ T.pairs \ T.fixed := fun hh => (mem_sdiff.mp hh).2 he
    exact (h.at_pair w ⟨e,h.marked he⟩).trans (dif_neg hn)
  have ha : h.complete w T.a T.a = 0 := zero (T.a,T.a) (by simp [fixed])
  have hb : h.complete w T.b T.b = 0 := zero (T.b,T.b) (by simp [fixed])
  obtain ⟨t,ht⟩ := h.loops.2 v
  rw [ht _ (h.in_space w),ha,hb]
  ring

def Valid.Keep (h : T.Valid) (w : T.Bits) : Prop :=
  (∀ u v, h.complete w u v = 0 ∨ h.complete w u v = 1) ∧ Local T.S (h.complete w)

def Valid.graph (h : T.Valid) (w : T.Bits) : SimpleGraph V where
  Adj u v := h.complete w u v = 1
  symm := by
    constructor
    intro u v he
    exact ((h.full.symmetric _ (h.in_space w)).apply u v).trans he
  loopless := by
    constructor
    intro u
    rw [h.diag_zero w u]
    exact zero_ne_one

def Valid.outputs (h : T.Valid) : Finset (SimpleGraph V) := by
  classical
  exact (univ.filter h.Keep).image h.graph

theorem Valid.mem_outputs (h : T.Valid) (G : SimpleGraph V) [DecidableRel G.Adj] :
    G ∈ h.outputs ↔ G.adjMatrix ℝ ∈ T.S ∧ Local T.S (G.adjMatrix ℝ) := by
  classical
  constructor
  · intro hg
    obtain ⟨w,hw,he⟩ := mem_image.mp hg
    have ok := (mem_filter.mp hw).2
    have ha : G.adjMatrix ℝ = h.complete w := by
      ext u v
      rw [SimpleGraph.adjMatrix_apply]
      split
      · next hadj =>
        rw [← he] at hadj
        exact Eq.symm hadj
      · next hadj =>
        rw [← he] at hadj
        exact ((ok.1 u v).resolve_right hadj).symm
    rw [ha]
    exact ⟨h.in_space w,ok.2⟩
  · rintro ⟨hm,hl⟩
    let w : T.Bits := fun e => decide (G.Adj e.val.1 e.val.2)
    have ha : h.complete w = G.adjMatrix ℝ := by
      apply congrArg Subtype.val (show (⟨h.complete w,h.in_space w⟩ : T.S) = ⟨_,hm⟩ from ?_)
      apply h.independent
      funext e
      change h.complete w e.val.1 e.val.2 = G.adjMatrix ℝ e.val.1 e.val.2
      rw [h.at_pair,SimpleGraph.adjMatrix_apply]
      by_cases he : e.val ∈ T.fixed
      · have hd : e.val.1 = e.val.2 := by
          simp only [fixed,mem_insert,mem_singleton] at he
          rcases he with he|he <;> rw [he]
        have hn : e.val ∉ T.pairs \ T.fixed := fun h' => (mem_sdiff.mp h').2 he
        simp [assignment,hn,hd]
      · have hp := mem_sdiff.mpr ⟨e.property,he⟩
        simp [assignment,hp,w]
    have ok : h.Keep w := by
      rw [Valid.Keep,ha]
      exact ⟨fun u v => by rw [SimpleGraph.adjMatrix_apply]; split <;> simp,hl⟩
    refine mem_image.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,ok⟩,?_⟩
    apply SimpleGraph.ext
    funext u v
    apply propext
    change h.complete w u v = 1 ↔ _
    rw [ha,SimpleGraph.adjMatrix_apply]
    simp

end Table

private def applyAt (z : V → ℝ) : (V → ℝ) →ₗ[ℝ] ℝ where
  toFun x := x ⬝ᵥ z
  map_add' _ _ := add_dotProduct _ _ _
  map_smul' _ _ := smul_dotProduct _ _ _

private theorem determines {P : Pattern V} {B : Finset (V × V)} (h : P.Chart B)
    {X Y : Matrix V V ℝ} (hx : X ∈ space P.frame) (hy : Y ∈ space P.frame)
    (he : ∀ e : ↥B, X e.val.1 e.val.2 = Y e.val.1 e.val.2) : X = Y := by
  obtain ⟨x,rfl⟩ := hx
  obtain ⟨y,rfl⟩ := hy
  have eq : applyAt x = applyAt y := by
    apply h.basis.ext
    intro e
    rw [h.at_pair]
    change P.label (e.val.1,e.val.2) ⬝ᵥ x = P.label (e.val.1,e.val.2) ⬝ᵥ y
    rw [← P.entry,← P.entry]
    exact he e
  ext u v
  change P.matrix x u v = P.matrix y u v
  rw [P.entry,P.entry]
  exact DFunLike.congr_fun eq (P.label (u,v))

theorem table_of_pattern {P : Pattern V} (h : P.Valid)
    (hi : integralPart (space P.frame) = space P.frame) :
    ∃ T : Table V, T.Valid ∧ T.S = space P.frame := by
  let T : Table V := ⟨⟨_,mem_spaces hi⟩,P.a,P.b,h.pairs⟩
  refine ⟨T,⟨full_space h.orthogonal,loops_of_pattern h,h.chart.marked,?_,h.chart.card,?_⟩,rfl⟩
  · intro e he
    obtain ⟨hb,hn⟩ := mem_sdiff.mp he
    have he' := (h.star_pairs hb).resolve_left hn
    exact ⟨he'.1,he'.2⟩
  · intro X Y he
    exact Subtype.ext (determines h.chart X.property Y.property (fun e => congrFun he e))

theorem equality_of_outputs {P : Pattern V} (h : P.Valid) {T : Table V} (ht : T.Valid)
    (he : T.S = space P.frame) : ht.outputs = h.outputs := by
  classical
  let _ : Nonempty V := ⟨P.a⟩
  apply Finset.ext
  intro G
  rw [ht.mem_outputs,h.mem_outputs,he]
  constructor
  · rintro ⟨⟨z,hz⟩,hl⟩
    let D : Modes (G.adjMatrix ℝ) := ⟨z,P.frame,h.orthogonal,h.rows,hz.symm⟩
    exact ⟨z,(local_iff D).mp hl,hz⟩
  · rintro ⟨z,hs,hz⟩
    let D : Modes (G.adjMatrix ℝ) := ⟨z,P.frame,h.orthogonal,h.rows,hz.symm⟩
    exact ⟨⟨z,hz⟩,(local_iff D).mpr hs⟩

/-- The finite family of all graphs obtained from integer layers and bits. -/
def allGraphs (V : Type*) [Fintype V] [DecidableEq V] : Finset (SimpleGraph V) := by
  classical
  exact (univ : Finset {T : Table V // T.Valid}).biUnion fun T => T.property.outputs

/-- A finite description purely by integer layers, linear completion and local spans. -/
theorem mem_allGraphs [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G ∈ allGraphs V ↔ (averageMixing G).rank = 2 := by
  classical
  constructor
  · intro hg
    obtain ⟨⟨T,h⟩,_,ht⟩ := mem_biUnion.mp hg
    obtain ⟨hm,hl⟩ := (h.mem_outputs G).mp ht
    exact sound G h.full h.loops hm hl
  · intro hr
    obtain ⟨P,z,h,hs,hg⟩ := pattern_exists G hr
    let D : Modes (G.adjMatrix ℝ) := ⟨z,P.frame,h.orthogonal,h.rows,hg.symm⟩
    have hd : D.mixing.rank = 2 := D.rank_from_pattern h rfl hs
    obtain ⟨T,ht,he⟩ := table_of_pattern h (integer_span G D hs hd)
    exact mem_biUnion.mpr ⟨⟨T,ht⟩,mem_univ _,(equality_of_outputs h ht he).symm ▸
      ((h.mem_outputs G).mpr ⟨z,hs,hg⟩)⟩

end SpectralMixing.Layers
end
