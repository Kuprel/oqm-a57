import A57.Hankel.Walks

/-!
# A single nonzero cross moment gives connectivity

The two marks lie in the same component exactly when a walk connects
them. As the pivot columns span, every vertex has a walk to a mark.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Hankel
open Matrix Finset A57.Boundary SpectralMixing SpectralMixing.Layers.Exact
variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {M : Mat V}

theorem reaches (he : liftMatrix M = G.adjMatrix ℝ) (i j : V) (k : ℕ)
    (h : (M^k) i j ≠ 0) : G.Reachable i j := by
  have hx : ((G.adjMatrix ℝ)^k) i j ≠ 0 := by
    rw [← he,← A57.Compute.lift_pow]
    exact (Rat.cast_ne_zero (α := ℝ)).mpr h
  by_contra hn
  have : IsEmpty {p : G.Walk i j | p.length = k} := ⟨fun p => hn ⟨p.val⟩⟩
  exact hx (by simp [count_walks])

theorem cross_step (he : liftMatrix M = G.adjMatrix ℝ) (hc : G.Connected) (i j : V) :
    ∃ k : Index V, (M ^ k.val) i j ≠ 0 := by
  obtain ⟨P,hP⟩ := hc.exists_isPath i j
  refine ⟨⟨P.length,by have := hP.length_lt; omega⟩,?_⟩
  have : Nonempty {p : G.Walk i j | p.length = P.length} := ⟨P,rfl⟩
  have hp : 0 < ((G.adjMatrix ℝ)^P.length) i j := by
    rw [count_walks]
    exact Nat.cast_pos.mpr Fintype.card_pos
  rw [← he,← A57.Compute.lift_pow] at hp
  exact (Rat.cast_ne_zero (α := ℝ)).mp hp.ne'

namespace Model
variable {S : Space V} {X F : Mat V} {q : Bool → V} {p : Pivots V}
  (D : Model S M q X F) (hT : S.B * S.T = S.C)
include D hT

theorem linked_iff : S.Linked ↔ ∃ k : Index V, (M ^ k.val) (q false) (q true) ≠ 0 := by
  simp only [Space.Linked,D.moments hT,seed,product,mulVec_single_one,single_dotProduct,
    one_mul,Matrix.col,Matrix.transpose_apply]

theorem connected (he : liftMatrix M = G.adjMatrix ℝ) (ha : S.Anchored p) (hl : S.Linked) :
    G.Connected := by
  obtain ⟨k,hk⟩ := (D.linked_iff hT).mp hl
  have hc := reaches he _ _ _ hk
  have via (u : V) : G.Reachable u (q false) := by
    have ex : ∃ i, X u i ≠ 0 := by
      by_contra! h
      have hh := congrArg (fun A : Mat V => A u u) D.right
      simp [Matrix.mul_apply,h] at hh
    obtain ⟨i,hi⟩ := ex
    rw [D.fixed hT ha] at hi
    have hu : G.Reachable u (q (p i).1) := reaches he _ _ (p i).2.val hi
    cases h : (p i).1
    · rwa [h] at hu
    · rw [h] at hu
      exact hu.trans hc.symm
  let _ : Nonempty V := ⟨q false⟩
  exact ⟨fun u v => (via u).trans (via v).symm⟩

end Model
end A57.Hankel
end
