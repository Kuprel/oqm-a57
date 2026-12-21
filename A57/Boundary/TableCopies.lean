import A57.Boundary.Unmarked

/-!
# Automorphisms from the copies of a table

For any spanning pair, its table occurs exactly once for each graph
automorphism. The pair itself can be read at time zero.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Boundary
open Matrix Finset SpectralMixing
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Views
variable {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]

theorem transported (π : G ≃g H) (p : Bool → V) :
    table (walks (G.adjMatrix ℝ) p) = table (walks (H.adjMatrix ℝ) (π ∘ p)) := by
  ext r
  simp only [table,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨π x,by rw [moves π]⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨x,rfl⟩ := π.surjective y
    exact ⟨x,by rw [moves π]⟩

theorem determined {p : Bool → V} (s : Spans (walks (G.adjMatrix ℝ) p))
    (π σ : G ≃g H) (h : π ∘ p = σ ∘ p) : π = σ := by
  have st : Spans (walks (H.adjMatrix ℝ) (π ∘ p)) := s.transfer π.toEquiv (moves π p)
  ext x
  apply st.distinct
  rw [← moves π,h,← moves σ]

def copies (G : SimpleGraph V) [DecidableRel G.Adj] (t : Table V) :=
  Nat.card {q : Bool → V // table (walks (G.adjMatrix ℝ) q) = t}

theorem automorphisms {t : Table V} (ht : t ∈ tables (walks (G.adjMatrix ℝ))) :
    copies G t = Nat.card (G ≃g G) := by
  obtain ⟨p,hp,rfl⟩ := mem.mp ht
  let f : (G ≃g G) → {q : Bool → V // table (walks (G.adjMatrix ℝ) q) =
      table (walks (G.adjMatrix ℝ) p)} := fun π => ⟨π ∘ p,(transported π p).symm⟩
  have hi : Function.Injective f := fun _ _ h => determined hp _ _ (congrArg Subtype.val h)
  have hs : Function.Surjective f := by
    intro q
    obtain ⟨π,hπ⟩ := same_table hp q.property.symm
    exact ⟨π,Subtype.ext hπ.symm⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)).symm

end Views

theorem automorphism_count (G : Layers.Target V) :
    Views.copies G.val (graphTable G.val) = Nat.card (G.val ≃g G.val) := by
  obtain ⟨D,_,H,e,he⟩ := outputs G
  rw [← he,Extension.graphTable_eq]
  exact Views.automorphisms ((D.extension H).canonical_mem e)

end A57.Boundary
end
