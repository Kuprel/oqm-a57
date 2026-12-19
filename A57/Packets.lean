import A57.Short

/-!
# Finite structural classification

The bases use rational pools, self-perpendicular subgroups and a finite
coefficient obstruction. Select the energies by perpendicular addition
and the visible differences. No graph is supplied to any selection or
to the comparison relation. The last theorem identifies the quotient.
-/

set_option autoImplicit false
noncomputable section
namespace A57.Order
open Matrix Finset SpectralMixing SpectralMixing.Layers Filter Topology
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

def bases (V : Type*) [Fintype V] [DecidableEq V] : Finset (Diagram V) :=
  (Diagram.finite_parameters V).toFinset.filter fun D => D.code.obstruction.Nonempty

theorem bases_eq (V : Type*) [Fintype V] [DecidableEq V] :
    bases V = Diagram.catalogue V := by
  ext E
  simp only [bases,Diagram.catalogue,mem_filter,E.code.obstruction_iff]

theorem basis_criterion (Q : Matrix V V ℝ) :
    (∃ E ∈ bases V, E.code.frame = Q) ↔
      ∃ (G : SimpleGraph V) (D : Modes (G.adjMatrix ℝ)),
        G.Connected ∧ (timeAverage G).rank = 2 ∧ D.Split ∧ D.Q = Q := by
  rw [bases_eq,Diagram.frames]

theorem all_for_basis (E : Diagram V) (M : Matrix V V ℝ) :
    M ∈ E.code.selected.image E.code.read ↔
      ∃ (G : SimpleGraph V) (D : Modes (G.adjMatrix ℝ)),
        G.adjMatrix ℝ = M ∧ G.Connected ∧ (timeAverage G).rank = 2 ∧
        D.Split ∧ D.Q = E.code.frame := by
  rw [← list_outputs E.code.orthogonal,E.code.selected_eq]
  unfold RootCode.elements matrices
  rw [show E.code.read = ⇑(form E.code.frame) from funext E.code.read_eq]

theorem count_basis (E : Diagram V) :
    (E.code.selected.image E.code.read).card = E.code.selected.card :=
  card_image_of_injective _ E.code.read_injective

def emit (V : Type*) [Fintype V] [DecidableEq V] : Finset (Matrix V V ℝ) :=
  (bases V).biUnion fun D => D.code.selected.image D.code.read

theorem emit_eq (V : Type*) [Fintype V] [DecidableEq V] :
    emit V = RootCode.generate V := by
  rw [emit,bases_eq,RootCode.generate,← Diagram.catalogues]
  ext M
  simp only [mem_biUnion,mem_image,RootCode.selected_eq]
  constructor
  · rintro ⟨E,hE,h⟩
    exact ⟨E.code,⟨E,hE,rfl⟩,h⟩
  · rintro ⟨_,⟨E,hE,rfl⟩,h⟩
    exact ⟨E,hE,h⟩

theorem all_graphs (M : Matrix V V ℝ) :
    M ∈ emit V ↔ ∃ G : SimpleGraph V, G.adjMatrix ℝ = M ∧
        G.Connected ∧ (timeAverage G).rank = 2 := by
  rw [emit_eq,RootCode.outputs]

theorem physical (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjMatrix ℝ ∈ emit V ↔ G.Connected ∧
      ∃! M : Matrix V V ℝ, (∀ u v, Tendsto (fun T : ℝ =>
        (∫ t in 0..T, ‖NormedSpace.exp (((t : ℂ) * Complex.I) • G.adjMatrix ℂ) u v‖ ^ 2) / T)
        atTop (𝓝 (M u v))) ∧ M.rank = 2 := by
  rw [emit_eq,RootCode.walk]

abbrev Packet (V : Type*) [Fintype V] [DecidableEq V] :=
  Σ d : ↥(bases V), ↥d.val.code.selected

namespace Packet
variable (p q : Packet V)

def code : RootCode V := p.fst.val.code
def value : V → ℝ := p.snd.val

theorem keep : (code p).Keep (value p) :=
  ((code p).mem_selected (value p)).mp p.snd.property

def matrix : Matrix V V ℝ := (code p).read (value p)

def Equivalent : Prop :=
  ∃ e : Equiv.Perm V, (code p).Matches (code q) (value p) (value q) e

def graph : SimpleGraph V := draw (((code p).keep_iff _).mp (keep p))

theorem matrix_graph : matrix p = (graph p).adjMatrix ℝ :=
  ((code p).read_eq (value p)).trans (matrix_draw (((code p).keep_iff _).mp (keep p)))

theorem edge (u v : V) : (graph p).Adj u v ↔
    pairing (code p).p ((code p).point u) (value p*(code p).point v) = 1 := by
  change (graph p).Adj u v ↔ matrix p u v = 1
  rw [matrix_graph,SimpleGraph.adjMatrix_apply]
  split <;> simp_all

theorem matrices (M : Matrix V V ℝ) : (∃ t : Packet V, matrix t = M) ↔ M ∈ emit V := by
  rw [emit,mem_biUnion]
  constructor
  · rintro ⟨⟨D,z⟩,rfl⟩
    exact ⟨D.val,D.property,mem_image.mpr ⟨z.val,z.property,rfl⟩⟩
  · rintro ⟨D,hD,h⟩
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    exact ⟨⟨⟨D,hD⟩,⟨z,hz⟩⟩,rfl⟩

theorem correct : (graph p).Connected ∧ (timeAverage (graph p)).rank = 2 := by
  rw [A57.walk_rank_iff]
  exact (physical (graph p)).mp ((matrices _).mp ⟨p,matrix_graph p⟩)

theorem generates (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∃ t : Packet V, graph t = G) ↔ G.Connected ∧ (timeAverage G).rank = 2 := by
  constructor
  · rintro ⟨t,rfl⟩
    have h := correct t
    have e : (inferInstance : DecidableRel (graph t).Adj) =
        (fun a b => Classical.propDecidable ((graph t).Adj a b)) := Subsingleton.elim _ _
    rw [← e] at h
    exact h
  · intro h
    rw [A57.walk_rank_iff,← physical,← matrices] at h
    obtain ⟨t,ht⟩ := h
    refine ⟨t,?_⟩
    ext u v
    rw [edge]
    change matrix t u v = 1 ↔ G.Adj u v
    rw [ht,SimpleGraph.adjMatrix_apply]
    split <;> simp_all

theorem isomorphic : Equivalent p q ↔ Nonempty (graph p ≃g graph q) :=
  RootCode.iso_iff (keep p) (keep q) (matrix_graph p) (matrix_graph q)

def relation (V : Type*) [Fintype V] [DecidableEq V] : Setoid (Packet V) where
  r := Equivalent
  iseqv := by
    constructor
    · exact fun p => (isomorphic p p).mpr ⟨SimpleGraph.Iso.refl⟩
    · rintro p q h
      obtain ⟨e⟩ := (isomorphic p q).mp h
      exact (isomorphic q p).mpr ⟨e.symm⟩
    · rintro p q t h k
      obtain ⟨e⟩ := (isomorphic p q).mp h
      obtain ⟨f⟩ := (isomorphic q t).mp k
      exact (isomorphic p t).mpr ⟨RelIso.trans e f⟩

def realize (V : Type*) [Fintype V] [DecidableEq V] :
    Quotient (relation V) → Quotient (graphSetoid V) :=
  Quotient.map (fun p => ⟨graph p,correct p⟩) fun p q h => (isomorphic p q).mp h

theorem bijection (V : Type*) [Fintype V] [DecidableEq V] :
    Function.Bijective (realize V) := by
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro a b h
    apply Quotient.sound
    exact (isomorphic a b).mpr (Quotient.exact h)
  · intro g
    refine Quotient.inductionOn g ?_
    rintro ⟨G,h⟩
    obtain ⟨p,rfl⟩ := (generates G).mpr h
    exact ⟨Quotient.mk _ p,rfl⟩

end Packet
end A57.Order
end
