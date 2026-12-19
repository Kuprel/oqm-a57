import A57.SeedCatalogue
import A57.Capacity

/-!
# The finite construction starting with at most 2 n scalars

No auxiliary pool or basis is an input. Generate the entire pool by
field signs. Screen the scalar data before forming the finite group.
The resulting diagrams are exactly the occurring diagrams.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Order
open Matrix Finset SpectralMixing
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Seed
variable (S : Seed V)

def Screen : Prop :=
  Module.Finite ℚ S.Ring ∧ (∑ b : S.Index, Module.finrank ℚ (S.factor b)) = Fintype.card V ∧
  Nonempty S.Places ∧ (∀ u, (S.rows u).card ≤ S.size.val) ∧
  ∀ (e : S.Places) (u : V),
    ∑ b, S.load e u b = 1 ∧ (S.rows u).card ≤ (S.active e u).card ∧
    ∀ b, ((S.rows u).card:ℝ) * S.load e u b ≤ 1

theorem screen {E : Diagram V} (h : S.Makes E) : S.Screen := by
  obtain ⟨e,_⟩ := h.2.2.2.2
  exact ⟨h.1,S.degree_sum h,⟨e⟩,S.row_bound h,fun f u =>
    ⟨S.total_load h f u,S.room h f u,S.capacity h f u⟩⟩

def pools : Set (Pool V) :=
  {P | ∃ (e : S.Places) (s : V → Bool), P.p = S.scale e s ∧ P.X = S.roots e}

theorem finite_pools : S.pools.Finite := by
  let f := fun x : S.Places × (V → Bool) => (S.scale x.1 x.2,S.roots x.1)
  let _ : Finite ↥(Set.range f) := Set.finite_coe_iff.mpr (Set.finite_range f)
  let g : ↥S.pools → ↥(Set.range f) := fun P => ⟨(P.val.p,P.val.X),by
    obtain ⟨e,s,hp,hx⟩ := P.property
    exact ⟨(e,s),Prod.ext hp.symm hx.symm⟩⟩
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective g
  rintro ⟨P,hP⟩ ⟨Q,hQ⟩ h
  apply Subtype.ext
  have hh : (P.p,P.X) = (Q.p,Q.X) := congrArg Subtype.val h
  cases P
  cases Q
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
  rfl

theorem finite_makes : {E : Diagram V | S.Makes E}.Finite := by
  apply (Diagram.finite_diagrams S.pools S.finite_pools).subset
  intro E h
  obtain ⟨e,s,hp,hx,_⟩ := h.2.2.2.2
  exact ⟨e,s,hp,hx⟩

def diagrams : Finset (Diagram V) := S.finite_makes.toFinset

def choices (V : Type*) [Fintype V] [DecidableEq V] : Finset (Seed V) :=
  (Set.finite_univ (α := Seed V)).toFinset.filter Screen

end Seed

def scalarList (V : Type*) [Fintype V] [DecidableEq V] : Finset (Diagram V) :=
  (Seed.choices V).biUnion fun S => S.diagrams.filter fun E => E.code.obstruction.Nonempty

theorem scalarList_eq (V : Type*) [Fintype V] [DecidableEq V] :
    scalarList V = bases V := by
  apply Finset.coe_injective
  rw [← scalar_diagrams]
  ext E
  simp only [scalarList,mem_coe,mem_biUnion,Seed.choices,mem_filter,Set.Finite.mem_toFinset,
    Set.mem_univ,true_and,Seed.diagrams,Set.mem_ofPred_eq,fromScalars]
  constructor
  · rintro ⟨S,_,h,hp⟩
    exact ⟨⟨S,h⟩,hp⟩
  · rintro ⟨⟨S,h⟩,hp⟩
    exact ⟨S,S.screen h,h,hp⟩

theorem scalarList_frames (Q : Matrix V V ℝ) :
    (∃ E ∈ scalarList V, E.code.frame = Q) ↔
      ∃ (G : SimpleGraph V) (D : Modes (G.adjMatrix ℝ)),
        G.Connected ∧ (timeAverage G).rank = 2 ∧ D.Split ∧ D.Q = Q := by
  rw [scalarList_eq,basis_criterion]

theorem scalarList_graphs (M : Matrix V V ℝ) :
    (∃ E ∈ scalarList V, ∃ z ∈ E.code.selected, E.code.read z = M) ↔
    ∃ G : SimpleGraph V, G.adjMatrix ℝ = M ∧ G.Connected ∧ (timeAverage G).rank = 2 := by
  rw [scalarList_eq,← all_graphs,emit]
  simp only [mem_biUnion,mem_image]

end A57.Order
end
