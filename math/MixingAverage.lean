import math.SpectralMixing
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Continuous time and the projector formula

The entrywise Cesàro limit of the actual unitary walk exists at every pair.
The proof retains cross terms at equal energies, including multiplicities.
-/

set_option autoImplicit false
noncomputable section
namespace SpectralMixing
open Matrix Finset Filter Topology MeasureTheory

variable {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}

namespace Modes

omit [DecidableEq V] in
private theorem exp_entries (x : V → ℂ) (i : V) :
    NormedSpace.exp x i = Complex.exp (x i) := by
  let f : (V → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
  have a := f.hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) x)
  have b := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (x i)
  rw [Complex.exp_eq_exp_ℂ]
  exact a.unique b

variable (D : Modes A)

private def unitBasis : (Matrix V V ℂ)ˣ where
  val := D.Q.map Complex.ofRealHom
  inv := D.Qᵀ.map Complex.ofRealHom
  val_inv := by
    rw [← Matrix.map_mul,D.rows,Matrix.map_one _ (map_zero _) (map_one _)]
  inv_val := by
    rw [← Matrix.map_mul,D.cols,Matrix.map_one _ (map_zero _) (map_one _)]

theorem amplitude (t : ℝ) (u v : V) :
    NormedSpace.exp (((t : ℂ) * Complex.I) • A.map Complex.ofRealHom) u v =
    ∑ i, Complex.exp (((D.energy i * t : ℝ) : ℂ) * Complex.I) *
          ((D.Q u i * D.Q v i : ℝ) : ℂ) := by
  let x : V → ℂ := fun i => ((D.energy i * t : ℝ) : ℂ) * Complex.I
  have eq : ((t : ℂ) * Complex.I) • A.map Complex.ofRealHom =
      (↑D.unitBasis : Matrix V V ℂ) * diagonal x * (↑D.unitBasis⁻¹ : Matrix V V ℂ) := by
    conv_lhs => rw [D.decomp,Matrix.map_mul,Matrix.map_mul,← Matrix.smul_mul,
      ← Matrix.mul_smul]
    have hd : ((t : ℂ) * Complex.I) • (diagonal D.energy).map Complex.ofRealHom =
        diagonal x := by
      ext i j
      by_cases hij : i = j
      · subst j
        change (t : ℂ) * Complex.I * (↑(diagonal D.energy i i) : ℂ) = _
        rw [diagonal_apply_eq,diagonal_apply_eq]
        simp only [x,Complex.ofReal_mul]
        ring
      · simp [Matrix.diagonal_apply_ne _ hij]
    rw [hd]
    rfl
  rw [eq,Matrix.exp_units_conj,Matrix.exp_diagonal,Matrix.mul_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_diagonal,exp_entries]
  change (D.Q u i : ℂ) * Complex.exp (x i) * (D.Q v i : ℂ) = _
  rw [Complex.ofReal_mul (D.Q u i)]
  unfold x
  ring

private theorem cross_term (a b c d t : ℝ) :
    (Complex.exp (↑(a*t) * Complex.I) * c *
      (starRingEnd ℂ) (Complex.exp (↑(b*t) * Complex.I) * d)).re =
    Real.cos ((a-b)*t) * (c*d) := by
  rw [map_mul,Complex.conj_ofReal,← Complex.exp_conj,map_mul,Complex.conj_I,
    Complex.conj_ofReal,mul_mul_mul_comm,← Complex.exp_add]
  have he : ↑(a*t) * Complex.I + ↑(b*t) * -Complex.I = ↑((a-b)*t) * Complex.I := by
    push_cast
    ring
  rw [he,← Complex.ofReal_mul,Complex.mul_re,Complex.exp_ofReal_mul_I_re]
  simp

theorem probability (t : ℝ) (u v : V) :
    Complex.normSq (NormedSpace.exp (((t : ℂ) * Complex.I) • A.map Complex.ofRealHom) u v) =
    ∑ i, ∑ j, Real.cos ((D.energy i - D.energy j)*t) *
      ((D.Q u i * D.Q v i) * (D.Q u j * D.Q v j)) := by
  have norm (z : ℂ) : Complex.normSq z = (z * (starRingEnd ℂ) z).re := by
    rw [Complex.mul_conj,Complex.ofReal_re]
  rw [norm,D.amplitude,map_sum,Finset.sum_mul_sum]
  simp only [Complex.re_sum,cross_term]

private theorem mean_cos (a b c : ℝ) :
    Tendsto (fun T : ℝ => T⁻¹ * ∫ t in 0..T, Real.cos ((a-b)*t)*c) atTop
      (𝓝 (if a = b then c else 0)) := by
  by_cases h : a = b
  · rw [if_pos h]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    simp [h,intervalIntegral.integral_const,← mul_assoc,inv_mul_cancel₀ hT.ne']
  · rw [if_neg h]
    have hz : a-b ≠ 0 := sub_ne_zero.mpr h
    have hbound : Tendsto (fun T : ℝ => T⁻¹ * Real.sin ((a-b)*T)) atTop (𝓝 0) := by
      apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
      apply squeeze_zero' _ _ (tendsto_inv_atTop_zero (𝕜 := ℝ))
      · exact Eventually.of_forall fun _ => abs_nonneg _
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
        simp only [Function.comp_apply,abs_mul,abs_of_pos (inv_pos.mpr hT)]
        exact mul_le_of_le_one_right (inv_nonneg.mpr hT.le) (Real.abs_sin_le_one _)
    have hl := hbound.mul_const ((a-b)⁻¹*c)
    rw [zero_mul] at hl
    apply hl.congr'
    exact Eventually.of_forall fun T => by
      dsimp only
      rw [intervalIntegral.integral_mul_const,
        intervalIntegral.integral_comp_mul_left Real.cos hz, integral_cos]
      simp only [mul_zero,Real.sin_zero,sub_zero,smul_eq_mul]
      ring

theorem mean_probability (u v : V) :
    Tendsto (fun T : ℝ => T⁻¹ * ∫ t in 0..T,
      Complex.normSq (NormedSpace.exp (((t : ℂ) * Complex.I) • A.map Complex.ofRealHom) u v))
      atTop (𝓝 (D.mixing u v)) := by
  let p := fun i j : V => (D.Q u i * D.Q v i) * (D.Q u j * D.Q v j)
  let g := fun i j : V => fun t : ℝ => Real.cos ((D.energy i - D.energy j)*t) * p i j
  have hg (i j : V) : Continuous (g i j) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul continuous_const
  have hi (T : ℝ) :
      T⁻¹ * (∫ t in 0..T, ∑ i, ∑ j, g i j t) =
      ∑ i, ∑ j, T⁻¹ * ∫ t in 0..T, g i j t := by
    rw [intervalIntegral.integral_finsetSum (f := fun i t => ∑ j, g i j t)
      (fun i _ => (continuous_finsetSum _ fun j _ => hg i j).intervalIntegrable _ _),
      Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum (f := g i)
      (fun j _ => (hg i j).intervalIntegrable _ _),Finset.mul_sum]
  have hmix : D.mixing u v =
      ∑ i, ∑ j, if D.energy i = D.energy j then p i j else 0 := by
    rw [D.gram,Matrix.mul_apply,Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases he : D.energy i = D.energy j <;> simp [feature,p,he]
    ring
  simp_rw [D.probability]
  change Tendsto (fun T : ℝ => T⁻¹ * (∫ t in 0..T, ∑ i, ∑ j, g i j t)) _ _
  simp_rw [hi,hmix]
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    mean_cos (D.energy i) (D.energy j) (p i j)

end Modes

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The finite-time average of the continuous-time transition probability. -/
def meanWalk (u v : V) (T : ℝ) : ℝ :=
  T⁻¹ * ∫ t in 0..T,
    Complex.normSq (NormedSpace.exp (((t : ℂ) * Complex.I) • G.adjMatrix ℂ) u v)

/-- The physical limit exists entrywise and equals the projector expression. -/
theorem meanWalk_tendsto (u v : V) :
    Tendsto (meanWalk G u v) atTop (𝓝 (averageMixing G u v)) := by
  have hm : (G.adjMatrix ℝ).map Complex.ofRealHom = G.adjMatrix ℂ := by
    ext i j
    by_cases h : G.Adj i j <;> simp [SimpleGraph.adjMatrix_apply,h]
  have h := (modes (adjacency_hermitian G)).mean_probability u v
  rw [hm] at h
  exact h

/-- Long-time average defined solely from the unitary walk. -/
def timeAverage : Matrix V V ℝ :=
  Matrix.of fun u v => limUnder atTop (meanWalk G u v)

theorem timeAverage_eq : timeAverage G = averageMixing G := by
  ext u v
  exact (meanWalk_tendsto G u v).limUnder_eq

end SpectralMixing
end
