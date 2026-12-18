import math.MixingLinear
import math.MixingAverage

/-!
# Classification up to graph isomorphism

A code consists of a valid covering table and an accepted bit word. Codes
are identified by transporting the space and reading back just the target
free coordinates. This relation involves no graph or mixing matrix.
-/

set_option autoImplicit false
noncomputable section
namespace SpectralMixing.Layers
open Matrix Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The intrinsic inverse is equivariant under a vertex permutation. -/
theorem compatible_reindex (e : Equiv.Perm V) (A B : Matrix V V ℝ) :
    Compatible (reindexAlgEquiv ℝ ℝ e A) (reindexAlgEquiv ℝ ℝ e B) ↔ Compatible A B := by
  let φ := reindexAlgEquiv ℝ ℝ e
  have hm (c : ℕ → ℝ) : combine (φ A) c = φ (combine A c) := by
    simp only [combine,map_sum,map_smul,map_pow]
  have he (M : Matrix V V ℝ) (i j : V) : φ M i j = M (e.symm i) (e.symm j) := rfl
  change Compatible (φ A) (φ B) ↔ _
  constructor
  · rintro ⟨hc,hl⟩
    refine ⟨show A * B = B * A from φ.injective (by rw [map_mul,map_mul,hc.eq]),fun u => ?_⟩
    obtain ⟨c,hh⟩ := hl (e u)
    refine ⟨c,fun v => ?_⟩
    simpa only [hm,he,Equiv.symm_apply_apply] using hh (e v)
  · rintro ⟨hc,hl⟩
    refine ⟨hc.map φ,fun u => ?_⟩
    obtain ⟨c,hh⟩ := hl (e.symm u)
    refine ⟨c,fun v => ?_⟩
    rw [hm,he,he,hh]

structure Code (V : Type*) [Fintype V] [DecidableEq V] where
  table : Table V
  valid : table.Valid
  covered : table.Covers
  word : table.Bits
  accepted : valid.rules.Accept word

namespace Code

instance : Fintype (Code V) :=
  Fintype.ofInjective (fun x => (⟨x.table,x.word⟩ : Σ T : Table V, T.Bits)) (by
    rintro ⟨T,h,p,x,hx⟩ ⟨S,g,q,y,hy⟩ he
    cases he
    rfl)

variable (x y : Code V)

def graph : SimpleGraph V := x.valid.draw x.word

def matrix : Matrix V V ℝ := x.valid.complete x.word

theorem mem : x.graph ∈ x.valid.outputs := by
  rw [← x.valid.linearOutputs_eq]
  exact mem_image.mpr ⟨x.word,mem_filter.mpr ⟨mem_univ _,x.accepted⟩,rfl⟩

theorem mem_covered : x.graph ∈ coveredOutputs V :=
  mem_biUnion.mpr
    ⟨⟨x.table,x.valid,x.covered⟩,mem_univ _,by
      change x.graph ∈ x.valid.linearOutputs
      rw [x.valid.linearOutputs_eq]
      exact x.mem⟩

theorem correct : x.graph.Connected ∧ (averageMixing x.graph).rank = 2 :=
  (mem_coveredOutputs x.graph).mp x.mem_covered

theorem correct_time : x.graph.Connected ∧ (timeAverage x.graph).rank = 2 := by
  rw [timeAverage_eq]
  exact x.correct

theorem generates (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∃ z : Code V, z.graph = G) ↔ G.Connected ∧ (averageMixing G).rank = 2 := by
  rw [← mem_coveredOutputs]
  constructor
  · rintro ⟨z,rfl⟩
    exact z.mem_covered
  · intro hg
    obtain ⟨⟨T,h,hc⟩,_,hw⟩ := mem_biUnion.mp hg
    change G ∈ h.linearOutputs at hw
    obtain ⟨w,ha,he⟩ := mem_image.mp hw
    exact ⟨⟨T,h,hc,w,(mem_filter.mp ha).2⟩,he⟩

theorem adj_iff (u v : V) : x.graph.Adj u v ↔ x.matrix u v = 1 :=
  (x.valid.rules_spec.2.2 x.word u v).symm

theorem matrix_eq : x.matrix = x.graph.adjMatrix ℝ := by
  ext u v
  rw [SimpleGraph.adjMatrix_apply,x.adj_iff]
  split
  · assumption
  · rename_i hn
    exact (((x.valid.rules_spec.1 _).mpr x.accepted).1 u v).resolve_right hn

/-- Compare the input data using an explicit bijection of the vertices.
Only the target free coordinates need to be read, not all pairs. -/
def Carries (e : Equiv.Perm V) : Prop :=
  (∀ B : Matrix V V ℝ, B ∈ x.table.S ↔ reindexAlgEquiv ℝ ℝ e B ∈ y.table.S) ∧
  ∀ k : y.table.Free, x.matrix (e.symm k.val.1) (e.symm k.val.2) = y.table.bits y.word k

theorem at_free (k : x.table.Free) :
    x.matrix k.val.1 k.val.2 = x.table.bits x.word k := by
  change x.valid.complete _ _ _ = _
  rw [x.valid.at_pair x.word ⟨k.val,(mem_sdiff.mp k.property).1⟩]
  exact dif_pos k.property

theorem carries_iff (e : Equiv.Perm V) :
    x.Carries y e ↔ reindexAlgEquiv ℝ ℝ e x.matrix = y.matrix := by
  let φ := reindexAlgEquiv ℝ ℝ e
  constructor
  · rintro ⟨hs,hw⟩
    have hm : φ x.matrix ∈ y.table.S := (hs _).mp (x.valid.in_space x.word)
    let M : y.table.S := ⟨φ x.matrix,hm⟩
    let N : y.table.S := ⟨y.matrix,y.valid.in_space y.word⟩
    suffices M = N from congrArg Subtype.val this
    apply y.valid.independent
    funext k
    change x.matrix (e.symm k.val.1) (e.symm k.val.2) = y.matrix k.val.1 k.val.2
    by_cases hk : k.val ∈ y.table.pairs \ y.table.fixed
    · exact (hw ⟨k.val,hk⟩).trans (y.at_free ⟨k.val,hk⟩).symm
    · have hf : k.val ∈ y.table.fixed := by
        by_contra h
        exact hk (mem_sdiff.mpr ⟨k.property,h⟩)
      have hd : k.val.1 = k.val.2 := by
        rcases mem_insert.mp hf with h|h
        · rw [h]
        · rw [mem_singleton.mp h]
      rw [hd]
      exact (x.valid.diag_zero _ _).trans (y.valid.diag_zero _ _).symm
  · intro ha
    constructor
    · intro B
      rw [x.valid.recover x.mem,y.valid.recover y.mem,← x.matrix_eq,← y.matrix_eq,← ha,
        compatible_reindex]
    · intro k
      change φ x.matrix k.val.1 k.val.2 = _
      exact (congrArg (fun M : Matrix V V ℝ => M k.val.1 k.val.2) ha).trans (y.at_free k)

/-- Equivalent codes are precisely those giving isomorphic graphs. -/
def Equivalent : Prop := ∃ e, x.Carries y e

theorem equivalent_iff : x.Equivalent y ↔ Nonempty (x.graph ≃g y.graph) := by
  constructor
  · rintro ⟨e,he⟩
    have hh := (x.carries_iff y e).mp he
    refine ⟨⟨e,?_⟩⟩
    intro u v
    rw [y.adj_iff,x.adj_iff,← hh]
    change x.matrix (e.symm (e u)) (e.symm (e v)) = 1 ↔ _
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  · rintro ⟨f⟩
    refine ⟨f.toEquiv,(x.carries_iff y f.toEquiv).mpr ?_⟩
    rw [x.matrix_eq,y.matrix_eq]
    ext u v
    change x.graph.adjMatrix ℝ (f.symm u) (f.symm v) = _
    rw [SimpleGraph.adjMatrix_apply,SimpleGraph.adjMatrix_apply,f.symm.map_rel_iff]

end Code

/-- Only the stated target appears on the graph side. -/
abbrev Target (V : Type*) [Fintype V] [DecidableEq V] :=
  {G : SimpleGraph V // G.Connected ∧ (timeAverage G).rank = 2}

def graphSetoid (V : Type*) [Fintype V] [DecidableEq V] : Setoid (Target V) where
  r X Y := Nonempty (X.val ≃g Y.val)
  iseqv := by
    constructor
    · exact fun _ => ⟨SimpleGraph.Iso.refl⟩
    · rintro _ _ ⟨e⟩
      exact ⟨e.symm⟩
    · rintro _ _ _ ⟨e⟩ ⟨f⟩
      exact ⟨RelIso.trans e f⟩

def codeSetoid (V : Type*) [Fintype V] [DecidableEq V] : Setoid (Code V) where
  r := Code.Equivalent
  iseqv := by
    constructor
    · exact fun x => (x.equivalent_iff x).mpr ⟨SimpleGraph.Iso.refl⟩
    · intro x y h
      obtain ⟨e⟩ := (x.equivalent_iff y).mp h
      exact (y.equivalent_iff x).mpr ⟨e.symm⟩
    · intro x y z h k
      obtain ⟨e⟩ := (x.equivalent_iff y).mp h
      obtain ⟨f⟩ := (y.equivalent_iff z).mp k
      exact (x.equivalent_iff z).mpr ⟨RelIso.trans e f⟩

/-- Send a class of codes to the isomorphism class of its constructed graph. -/
def realize (V : Type*) [Fintype V] [DecidableEq V] :
    Quotient (codeSetoid V) → Quotient (graphSetoid V) :=
  Quotient.map (fun c => ⟨c.graph,c.correct_time⟩) fun x y h => (x.equivalent_iff y).mp h

theorem realize_bijective (V : Type*) [Fintype V] [DecidableEq V] :
    Function.Bijective (realize V) := by
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro a b h
    apply Quotient.sound
    exact (a.equivalent_iff b).mpr (Quotient.exact h)
  · intro g
    refine Quotient.inductionOn g ?_
    rintro ⟨G,h⟩
    rw [timeAverage_eq] at h
    obtain ⟨x,rfl⟩ := (Code.generates G).mpr h
    exact ⟨Quotient.mk _ x,rfl⟩

end SpectralMixing.Layers
end
