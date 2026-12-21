import A57.Hankel.Walks

/-!
# Reading the time-average rank from the rational segment

Every vertex and both marks are tested with the same elimination.
The model identifies the result with the affine relation on the actual
rows, without any simplicity hypothesis.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Hankel
open Matrix Finset A57.Boundary SpectralMixing SpectralMixing.Layers.Exact
variable {V : Type*} [Fintype V] [LinearOrder V]

def Segment (S : Space V) (F : Mat V) : Prop :=
  S.Distinct ∧ ∀ u, Between (point S.T (S.mark false)) (point S.T (S.mark true))
    (point S.T (F.col u))

theorem physical {N : RealMat V} {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : N = G.adjMatrix ℝ) (hn : N.IsHermitian) : (modes hn).mixing = timeAverage G := by
  subst N
  rw [timeAverage_eq]
  rfl

namespace Model
variable {S : Space V} {M X F : Mat V} {q : Bool → V}
  (D : Model S M q X F) (hT : S.B * S.T = S.C)
  (R : Modes (liftMatrix M))

include D
theorem real_left : liftMatrix F * liftMatrix X = 1 := by
  rw [← lift_mul,D.left,lift_identity]

theorem real_label (b : Bool) : liftMatrix X *ᵥ liftVec (S.mark b) = Pi.single (q b) 1 := by
  rw [← lift_action,D.label,lift_unit]

theorem real_vertex (u : V) : liftMatrix X *ᵥ liftVec (F.col u) = Pi.single u 1 := by
  rw [← lift_action,D.vertex,lift_unit]

include hT
theorem real_shift : liftMatrix X * liftMatrix S.T = liftMatrix M * liftMatrix X := by
  rw [← lift_mul,D.shift hT,lift_mul]

theorem distinct_iff :
    S.Distinct ↔ R.feature.row (q false) ≠ R.feature.row (q true) := by
  unfold Space.Distinct
  exact not_congr (same_point R (D.real_shift hT) D.real_left (D.real_label false)
    (D.real_label true))

theorem line_iff (hd : S.Distinct) (u : V) :
    Between (point S.T (S.mark false)) (point S.T (S.mark true)) (point S.T (F.col u)) ↔
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∀ i,
        R.feature.row u i =
        (1-t)*R.feature.row (q false) i + t*R.feature.row (q true) i :=
  profile R (D.real_shift hT) D.real_left (D.real_vertex u)
    (D.real_label false) (D.real_label true) hd

theorem segment_iff : Segment S F ↔ Endpoints R.mixing q := by
  have hn : S.Distinct ↔ R.mixing.row (q false) ≠ R.mixing.row (q true) :=
    (D.distinct_iff hT R).trans (not_congr (same_row R _ _))
  unfold Segment Endpoints
  rw [← hn]
  refine and_congr_right fun hd => ?_
  simp only [D.line_iff hT R hd,row_affine]

theorem rank (hs : Segment S F) : R.mixing.rank = 2 := by
  let _ : Nonempty V := ⟨q false⟩
  refine R.mixing_line.mpr ⟨q false,q true,(D.distinct_iff hT R).mp hs.1,fun u => ?_⟩
  obtain ⟨t,_,_,he⟩ := (D.line_iff hT R hs.1 u).mp (hs.2 u)
  exact ⟨t,he⟩

theorem mixing {G : SimpleGraph V} [DecidableRel G.Adj] (he : liftMatrix M = G.adjMatrix ℝ) :
    Segment S F ↔ Endpoints (timeAverage G) q := by
  have hm : (liftMatrix M).IsHermitian := by rw [he]; exact adjacency_hermitian G
  rw [← physical he hm]
  exact D.segment_iff hT (modes hm)

theorem time_rank {G : SimpleGraph V} [DecidableRel G.Adj]
    (he : liftMatrix M = G.adjMatrix ℝ) (hs : Segment S F) :
    (timeAverage G).rank = 2 := by
  have hm : (liftMatrix M).IsHermitian := by rw [he]; exact adjacency_hermitian G
  rw [← physical he hm]
  exact D.rank hT (modes hm) hs

end Model
end A57.Hankel
end
