import A57.Boundary.ShellTables

/-!
# A list with exactly one integer table per graph up to isomorphism

Take the union of the canonical tables from the surviving subgroups.
No graph or labelling is used to form this finite set. Its elements
are in bijection with the unmarked isomorphism classes in the problem.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Boundary
open Matrix Finset SpectralMixing
open scoped Classical

def unmarked (V : Type*) [Fintype V] : Finset (Table V) :=
  (Data.list V).biUnion fun D =>
    (univ : Finset ↥D.survivors).image fun H => (D.extension H).canonical

variable {V : Type*} [Fintype V] [DecidableEq V]

def graphTable (G : SimpleGraph V) [DecidableRel G.Adj] : Table V :=
  Views.least (Views.tables (Views.walks (G.adjMatrix ℝ)))

theorem Extension.graphTable_eq {D : Data V} (E : Extension D) (e : V ≃ ↥E.shell)
    [DecidableRel (E.graph e).Adj] : graphTable (E.graph e) = E.canonical := by
  rw [graphTable,← E.adjacency e,← E.tables_eq e,Extension.canonical]

theorem outputs (G : Layers.Target V) :
    ∃ D ∈ Data.list V, ∃ H : ↥D.survivors, ∃ e : V ≃ ↥(D.extension H).shell,
      (D.extension H).graph e = G.val := by
  obtain ⟨D,hd,H,e,he⟩ := (matrices (G.val.adjMatrix ℝ)).mpr
    ⟨G.val,rfl,G.property.1,(walk_rank_iff _ _).mp G.property.2⟩
  refine ⟨D,hd,H,e,?_⟩
  ext u v
  change (D.extension H).matrix e u v = 1 ↔ G.val.Adj u v
  rw [he,Views.edge]

theorem unmarked_iff (t : Table V) :
    t ∈ unmarked V ↔ ∃ G : Layers.Target V, graphTable G.val = t := by
  constructor
  · intro h
    obtain ⟨D,_,hs⟩ := mem_biUnion.mp h
    obtain ⟨H,_,rfl⟩ := mem_image.mp hs
    let E := D.extension H
    obtain ⟨e⟩ := E.full_iff.mp (D.full H)
    exact ⟨⟨E.graph e,E.connected e,E.rank e⟩,E.graphTable_eq e⟩
  · rintro ⟨G,rfl⟩
    obtain ⟨D,hd,H,e,he⟩ := outputs G
    rw [← he,Extension.graphTable_eq]
    exact mem_biUnion.mpr ⟨D,hd,mem_image.mpr ⟨H,mem_univ _,rfl⟩⟩

/-- Equality of the canonical integer tables tests isomorphism. -/
theorem graphTable_iff (G H : Layers.Target V) :
    graphTable G.val = graphTable H.val ↔ Nonempty (G.val ≃g H.val) := by
  obtain ⟨D,_,P,e,he⟩ := outputs G
  obtain ⟨F,_,Q,f,hf⟩ := outputs H
  rw [← he,← hf,Extension.graphTable_eq,Extension.graphTable_eq]
  exact Extension.canonical_iff _ e _ f

def classify (V : Type*) [Fintype V] [DecidableEq V] :
    Quotient (Layers.graphSetoid V) → ↥(unmarked V) :=
  Quotient.lift (fun G : Layers.Target V =>
    (⟨graphTable G.val,(unmarked_iff _).mpr ⟨G,rfl⟩⟩ : ↥(unmarked V)))
    (fun G H h => Subtype.ext ((graphTable_iff G H).mpr h))

theorem unmarked_bijection (V : Type*) [Fintype V] [DecidableEq V] :
    Function.Bijective (classify V) := by
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro G H h
    exact Quotient.sound ((graphTable_iff G H).mp (congrArg Subtype.val h))
  · intro t
    obtain ⟨G,hG⟩ := (unmarked_iff _).mp t.property
    exact ⟨Quotient.mk _ G,Subtype.ext hG⟩

/-- Number of connected simple graphs of average mixing rank two
up to ordinary graph isomorphism. -/
theorem unmarked_count (V : Type*) [Fintype V] [DecidableEq V] :
    Nat.card (Quotient (Layers.graphSetoid V)) = (unmarked V).card := by
  rw [Nat.card_congr (Equiv.ofBijective _ (unmarked_bijection V)),
    Nat.card_eq_fintype_card,Fintype.card_coe]

end A57.Boundary
end
