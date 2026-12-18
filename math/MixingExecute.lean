import math.MixingInputs

/-!
# Correctness of the executable recipe

The rational score calculation and the rational determinant test agree
word by word with the paper's real linear map. The set of all matrices
returned is exactly the set of adjacency matrices of the stated graphs.
-/

set_option autoImplicit false
noncomputable section
namespace SpectralMixing.Layers.Exact
open Matrix Finset Submodule

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Recipe
variable (D : Recipe V)

theorem solves (hd : D.rows.det ≠ 0) (w : D.Bits) :
    D.rows *ᵥ D.weights w = D.pad w := by
  have he : D.weights w = (D.rows.det)⁻¹ • D.rows.cramer (D.pad w) := by
    ext i
    simp [weights,exactDet_eq,Matrix.cramer_apply]
  rw [he,mulVec_smul,Matrix.mulVec_cramer,inv_smul_smul₀ hd]

theorem at_cell (hd : D.rows.det ≠ 0) (w : D.Bits) (k : V) :
    D.scores w (D.cell k).1 (D.cell k).2 = D.pad w k := by
  refine Eq.trans ?_ (congrFun (D.solves hd w) k)
  rw [scores,Matrix.sum_apply,Matrix.mulVec,dotProduct]
  exact sum_congr rfl fun i _ => mul_comm _ _

theorem scores_mem (w : D.Bits) : liftMatrix (D.scores w) ∈ D.table.S := by
  have he : liftMatrix (D.scores w) = ∑ i, (D.weights w i : ℝ) • D.realLayer i := by
    ext u v
    change (((∑ i, D.weights w i • D.layer i) u v : ℚ) : ℝ) = _
    rw [Matrix.sum_apply,Rat.cast_sum,Matrix.sum_apply]
    exact sum_congr rfl fun i _ => Rat.cast_mul _ _
  rw [he]
  exact D.table.S.sum_mem fun i _ => D.table.S.smul_mem _ (D.mem i)

theorem complete_eq (hd : D.Ready) (h : D.table.Valid) (w : D.Bits) :
    liftMatrix (D.scores w) = h.complete w := by
  have hn := D.det_iff.mpr ⟨(D.ready_iff.mp hd).2.2.1,h.independent⟩
  suffices (⟨_,D.scores_mem w⟩ : D.table.S) = ⟨_,h.in_space w⟩ from congrArg Subtype.val this
  apply h.independent
  funext e
  change ((D.scores w e.val.1 e.val.2 : ℚ) : ℝ) = h.complete w e.val.1 e.val.2
  erw [h.at_pair w e]
  obtain ⟨p,hp⟩ := e
  obtain ⟨i,_,rfl⟩ := mem_image.mp (show p ∈ D.positions from hp)
  change (D.scores w (D.cell i).1 (D.cell i).2 : ℝ) = _
  rw [D.at_cell hn]
  change (D.pad w i : ℝ) =
    (if he : D.cell i ∈ D.positions \ D.fixed then
      if w ⟨D.cell i,he⟩ then (1 : ℝ) else 0 else 0)
  unfold pad
  split_ifs <;> norm_num

theorem lift_skew (p : V × V × V) :
    liftMatrix (D.skew p) = alternating p.1 (D.realLayer p.2.1) (D.realLayer p.2.2) := by
  have hu (X Y : Matrix V V ℝ) (i j : V) :
      (X * diagonal (Pi.single p.1 (1 : ℝ)) * Y) i j = X i p.1 * Y p.1 j := by
    rw [Matrix.mul_apply,sum_eq_single p.1]
    · simp [Matrix.mul_diagonal]
    · intro k _ hk
      simp [Matrix.mul_diagonal,hk]
    · simp
  ext i j
  simp only [alternating,Matrix.sub_apply,hu]
  simp [realLayer,liftMatrix,skew]

theorem skew_span :
    span ℝ (Set.range (liftMatrix ∘ D.skew)) = alternatingSpace (D.table.S : Set (Matrix V V ℝ)) := by
  change _ = alternatingSpace (↑(span ℝ (Set.range D.realLayer)) : Set (Matrix V V ℝ))
  rw [alternating_span]
  apply congrArg (span ℝ)
  ext X
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨p.1,_,Set.mem_range_self p.2.1,_,Set.mem_range_self p.2.2,(D.lift_skew p).symm⟩
  · rintro ⟨u,_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
    exact ⟨(u,i,j),D.lift_skew (u,i,j)⟩

private def bracket (M : Matrix V V ℝ) : Matrix V V ℝ →ₗ[ℝ] Matrix V V ℝ where
  toFun X := M * X - X * M
  map_add' X Y := by simp only [Matrix.mul_add,Matrix.add_mul]; abel
  map_smul' t X := by simp only [Matrix.mul_smul,Matrix.smul_mul,smul_sub,RingHom.id_apply]

theorem gram_iff (hd : D.Ready) (M : Matrix V V ℚ) :
    gramDet (D.response M) D.pick ≠ 0 ↔ Separated D.table.S (liftMatrix M) := by
  have he (i : V × V × V) :
      liftMatrix (D.response M i) = bracket (liftMatrix M) (liftMatrix (D.skew i)) := by
    rw [response,lift_sub,lift_mul,lift_mul]
    rfl
  rw [image_iff (D.ready_iff.mp hd).2.2.2 _ _ he,D.skew_span]
  exact ⟨fun h X hx hc => h _ hx (sub_eq_zero.mpr hc.eq),
    fun h X hx he => h _ hx (sub_eq_zero.mp he)⟩

/-- The computed scores and checked determinants realize the exact same
test, on all words including those with a nonbinary entry. -/
theorem test_iff (hd : D.Ready) (h : D.table.Valid) (w : D.Bits) :
    D.WordTest (D.scores w) ↔ h.Keep w := by
  let _ : Nonempty V := ⟨D.a⟩
  unfold Table.Valid.Keep
  erw [WordTest,D.gram_iff hd,D.complete_eq hd h w,separated_local h.full (h.in_space w)]
  apply and_congr_left
  intro _
  erw [← D.complete_eq hd h w]
  apply forall_congr'
  intro u
  apply forall_congr'
  intro v
  change _ ↔ (D.scores w u v : ℝ) = 0 ∨ (D.scores w u v : ℝ) = 1
  norm_cast

/-- Exact identification of every returned matrix, without assuming that
the candidate output was an adjacency matrix to begin with. -/
theorem outputs (M : Matrix V V ℚ) :
    (∃ (D : Recipe V) (w : D.Bits), D.run w = some M) ↔
      ∃ x : Code V, liftMatrix M = x.matrix := by
  constructor
  · rintro ⟨R,w,hw⟩
    obtain ⟨hd,ht,rfl⟩ := (R.run_iff w M).mp hw
    obtain ⟨hv,hc,_,_⟩ := R.ready_iff.mp hd
    exact ⟨⟨R.table,hv,hc,w,(hv.rules_spec.1 _).mp ((R.test_iff hd hv w).mp ht)⟩,
      R.complete_eq hd hv w⟩
  · rintro ⟨⟨T,h,hc,w,hw⟩,he⟩
    obtain ⟨R,hd,rfl⟩ := encode h hc
    refine ⟨R,w,(R.run_iff w M).mpr ⟨hd,(R.test_iff hd h w).mpr
      ((h.rules_spec.1 _).mpr hw),lift_injective ?_⟩⟩
    exact (R.complete_eq hd h w).trans he.symm

theorem generates (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∃ (R : Recipe V) (w : R.Bits), R.run w = some (G.adjMatrix ℚ)) ↔
      G.Connected ∧ (timeAverage G).rank = 2 := by
  rw [outputs,timeAverage_eq,← Code.generates]
  apply exists_congr
  intro x
  have adj : liftMatrix (G.adjMatrix ℚ) = G.adjMatrix ℝ := by
    ext u v
    by_cases h : G.Adj u v <;> simp [liftMatrix,SimpleGraph.adjMatrix_apply,h]
  rw [adj]
  constructor
  · intro he
    apply SimpleGraph.ext
    funext u v
    apply propext
    rw [x.adj_iff,← he,SimpleGraph.adjMatrix_apply]
    split <;> simp_all
  · intro he
    have hm := x.matrix_eq
    rw [hm]
    ext u v
    simp only [SimpleGraph.adjMatrix_apply]
    simp [he]

end Recipe
end SpectralMixing.Layers.Exact
end
