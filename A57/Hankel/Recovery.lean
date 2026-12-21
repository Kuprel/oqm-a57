import A57.Hankel.Candidates
import A57.Hankel.Uniqueness

/-!
# Recovering a successful support from every marked graph

All inverse columns pass. Their occupied residues are compatible, so the
weight bound forces the selected set to consist of precisely these columns.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Hankel
open Matrix Finset A57.Boundary SpectralMixing SpectralMixing.Layers.Exact
open scoped Classical
variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {X F : Mat V} {S : Space V} {q : Bool → V} {w : Word V} {p : Pivots V}

def occupied (F : Mat V) := univ.image fun u => residue (F.col u)

namespace Model
variable (D : Model S (G.adjMatrix ℚ) q X F)
include D

theorem injective : Function.Injective F.col := by
  intro i j e
  have eq := D.vertex i
  rw [e,D.vertex] at eq
  by_contra hn
  have := congrFun eq j
  simp [hn] at this

theorem safe (h : S.Valid w p) (hs : Segment S F) : S.Safe (occupied F) := by
  intro x hx y hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  rw [Space.compatible h (D.eligible h hs i) (D.eligible h hs j),D.basis,D.col_entry]
  exact ⟨by split <;> simp [Whole],adj_integral G i j⟩

theorem contains (h : S.Valid w p) (hs : Segment S F) (u : V) :
    F.col u ∈ S.shell p (occupied F) :=
  mem_filter.mpr ⟨D.belongs h hs u,mem_image.mpr ⟨u,mem_univ _,rfl⟩⟩

theorem exhausted (h : S.Valid w p) (hs : Segment S F) :
    univ.image F.col = S.shell p (occupied F) := by
  apply eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨u,_,rfl⟩ := mem_image.mp hy
    exact D.contains h hs u
  · rw [card_image_of_injective _ D.injective,card_univ]
    exact Space.capacity h (D.safe h hs)

theorem hit (h : S.Valid w p) (hs : Segment S F) : occupied F ∈ S.hits w p := by
  refine Space.accepted.mpr ⟨h,?_,D.safe h hs,fun b => ?_,?_⟩
  · intro x hx
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨_,D.belongs h hs u,rfl⟩
  · rw [← D.to_column _ _ (D.label b)]
    exact D.contains h hs _
  · rw [← D.exhausted h hs,card_image_of_injective _ D.injective,card_univ]

theorem choice (h : S.Valid w p) (hs : Segment S F) : ∃ a : Choices S w p, a.F = F := by
  let U : ↥(S.hits w p) := ⟨_,D.hit h hs⟩
  let f : V → ↥(S.shell p U.val) := fun u => ⟨F.col u,D.contains h hs u⟩
  have hi : Function.Injective f := fun _ _ e => D.injective (congrArg Subtype.val e)
  have he : Function.Surjective f := by
    intro x
    have hx : x.val ∈ univ.image F.col := by rw [D.exhausted h hs]; exact x.property
    obtain ⟨u,_,hu⟩ := mem_image.mp hx
    exact ⟨u,Subtype.ext hu⟩
  exact ⟨⟨U,Equiv.ofBijective f ⟨hi,he⟩⟩,rfl⟩

theorem produces (h : S.Valid w p) (hs : Segment S F) :
    ∃ a : Choices S w p, a.output = (G.adjMatrix ℝ,q) := by
  obtain ⟨a,rfl⟩ := D.choice h hs
  refine ⟨a,Prod.ext ?_ ?_⟩
  · change liftMatrix a.M = G.adjMatrix ℝ
    have hm : a.M = G.adjMatrix ℚ := by
      ext i j
      rw [← a.model.col_entry,D.col_entry]
    rw [hm,A57.lift_adjacency]
  · change a.q = q
    funext b
    apply D.injective
    rw [a.label,D.to_column _ _ (D.label b)]

end Model

theorem everything (hd : (form w p false).det ≠ 0)
    (x : Pair V) (hx : x ∈ marked (decode w)) :
    ∃ a : Choices (space w p) w p, a.output = x := by
  rcases x with ⟨M,q⟩
  change walkRecord M q = decode w ∧ ∃ G : SimpleGraph V,
    G.adjMatrix ℝ = M ∧ G.Connected ∧ (timeAverage G).rank = 2 ∧ Endpoints (timeAverage G) q at hx
  obtain ⟨hw,G,rfl,hc,_,hp⟩ := hx
  have D := recover (q := q) p (adj_symm G) (by rw [A57.lift_adjacency,hw]) hd
  obtain ⟨h,hs⟩ := Model.validate hw hc hp hd D
  exact D.produces h hs

end A57.Hankel
end
