import A57.Gap.Kept

/-!
# A second budget within the classes

Keep just the two diagonal blocks of 2A+I-J. Their squared Frobenius
norm is independent of the edges. For a supported eigenvector the new
charge is the same shifted odd square as in the first budget.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Signs
open Matrix Finset SpectralMixing A57.Order
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : Modes (G.adjMatrix ℝ)}

namespace Sides
variable (S : Sides D) {i j f : V}

def band (u v : V) : ℝ := if S.side v = S.side u then
  2*G.adjMatrix ℝ v u + (if v = u then 1 else 0) - 1 else 0

def inside (i : V) := ∑ u, (S.band u ⬝ᵥ D.Q.col i)^2

theorem inside_nonneg (i : V) : 0 ≤ S.inside i := sum_nonneg fun _ _ => sq_nonneg _

theorem band_sq (u : V) :
    S.band u ⬝ᵥ S.band u = (S.size (S.side u):ℝ) - 1 := by
  have h (v : V) : S.band u v * S.band u v =
      (if S.side v = S.side u then (1:ℝ) else 0) - (if v = u then 1 else 0) := by
    by_cases he : v = u
    · simp [he,band,SimpleGraph.adjMatrix_apply]
    · by_cases ha : G.Adj v u <;> by_cases hs : S.side v = S.side u <;>
        norm_num [band,he,ha,hs,SimpleGraph.adjMatrix_apply]
  simp [dotProduct,h,sum_sub_distrib,sum_boole,size,level]

theorem within_budget :
    (∑ i, S.inside i) = (S.size false:ℝ)*(S.size false-1:ℝ) +
      (S.size true:ℝ)*(S.size true-1:ℝ) := by
  have h (u : V) : (∑ i, (S.band u ⬝ᵥ D.Q.col i)^2) = (S.size (S.side u):ℝ) - 1 := by
    simp only [_root_.sq,← parseval D,S.band_sq]
  have e (b : Bool) : (∑ u ∈ S.level b, ((S.size (S.side u):ℝ)-1)) =
      (S.size b:ℝ)*(S.size b-1:ℝ) := by
    rw [sum_congr rfl (fun u hu => congrArg (fun c => (S.size c:ℝ)-1) ((S.mem u b).mp hu)),
      sum_const,nsmul_eq_mul,size]
  unfold inside
  rw [sum_comm]
  simp only [h]
  rw [← S.across,e,e]

theorem same_block (u : V) (z : V → ℝ) (h : ∀ v, S.side v ≠ S.side u → z v = 0)
    (hz : ∑ v, z v = 0) :
    S.band u ⬝ᵥ z = 2*(∑ v, G.adjMatrix ℝ v u * z v) + z u := by
  have he (v : V) : S.band u v * z v =
      2*(G.adjMatrix ℝ v u * z v) + (if v = u then z v else 0) - z v := by
    by_cases hs : S.side v = S.side u
    · rw [band,if_pos hs]
      split <;> ring
    · rw [h v hs]
      simp
  simp only [dotProduct,he,sum_sub_distrib,sum_add_distrib,← Finset.mul_sum,sum_ite_eq',
    mem_univ,if_true,hz,sub_zero]

theorem supported_inside (hp : Positive D f) {b : Bool} (h : S.amp i (!b) = 0) :
    S.inside i = cost (D.energy i) := by
  have he (u : V) : S.band u ⬝ᵥ D.Q.col i = (2 * D.energy i + 1) * D.Q u i := by
    by_cases hu : S.side u = b
    · rw [S.same_block u (D.Q.col i) (fun v hv => S.on_level h (by rwa [hu] at hv)) (S.lone_sum hp h)]
      simp only [Matrix.col_apply,eigen]
      ring
    · rw [S.on_level h hu,mul_zero,dotProduct]
      apply sum_eq_zero
      intro v _
      by_cases e : S.side v = b
      · simp [band,e,Ne.symm hu]
      · rw [col_apply,S.on_level h e,mul_zero]
  have h1 : ∑ u, D.Q u i ^ 2 = 1 := by
    simpa only [mul_apply,transpose_apply,one_apply,if_true,_root_.sq] using
      congrFun (congrFun D.cols i) i
  simp only [inside,he,mul_pow,← Finset.mul_sum,h1,mul_one,cost]

end Sides
end A57.Signs
end
