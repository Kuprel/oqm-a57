import A57.Hankel.Validation

/-!
# Inverse columns of the walk basis belong to the pool

The samples at a vertex are the walk counts to that vertex. Multiplying
by C instead of B takes one additional step.
-/
set_option autoImplicit false
namespace A57.Hankel
open Matrix Finset A57.Boundary SpectralMixing SpectralMixing.Layers.Exact
variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {X F : Mat V} {S : Space V} {q : Bool → V} {w : Word V} {p : Pivots V}

theorem walk_count (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (i j : V) :
    ∃ d : ℕ, d ≤ Fintype.card V ^ k ∧ (G.adjMatrix ℚ ^ k) i j = d := by
  obtain ⟨d,hd,e⟩ := Alphabet.power_bound G k i j
  refine ⟨d,hd,(Rat.cast_inj (α := ℝ)).mp ?_⟩
  rw [← A57.lift_adjacency,← A57.Compute.lift_pow] at e
  rw [Rat.cast_natCast]
  exact e

theorem walk_whole (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (i j : V) :
    Whole ((G.adjMatrix ℚ ^ k) i j) := by
  obtain ⟨d,_,e⟩ := walk_count G k i j
  simp [e,Whole]

namespace Model
variable (D : Model S (G.adjMatrix ℚ) q X F)
include D

theorem sample (h : S.Valid w p) (u i : V) :
    (S.B *ᵥ F.col u) i = (G.adjMatrix ℚ ^ (p i).2.val) u (q (p i).1) := by
  rw [D.coord,D.fixed h.shift h.anchored]
  rfl

theorem one_more (h : S.Valid w p) (u i : V) :
    (S.C *ᵥ F.col u) i = (G.adjMatrix ℚ ^ ((p i).2.val + 1)) (q (p i).1) u := by
  rw [← D.shifted,← mulVec_mulVec,D.vertex,← mulVec_mulVec,
    D.fixed h.shift h.anchored,pairing p q (adj_symm G),mulVec_mulVec,pow_succ,
    mulVec_single_one]
  rfl

theorem eligible (h : S.Valid w p) (hs : Segment S F) (u : V) : S.Eligible (F.col u) := by
  refine ⟨fun i => ?_,fun i => ?_,?_,?_,hs.2 u⟩
  · rw [D.sample h]
    exact walk_whole _ _ _ _
  · rw [D.one_more h]
    exact walk_whole _ _ _ _
  · rw [D.basis,if_pos rfl]
  · rw [← D.metric,metric_value,D.total,D.vertex,dotProduct_single,Pi.one_apply,one_mul]

theorem belongs (h : S.Valid w p) (hs : Segment S F) (u : V) :
    F.col u ∈ S.pool p := by
  refine (Space.in_pool h).mpr ⟨D.eligible h hs u,fun i => ?_⟩
  rw [D.sample h]
  exact walk_count _ _ _ _

end Model
end A57.Hankel
