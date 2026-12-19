import A57.RationalAlgebra
import Mathlib.RingTheory.Trace.Defs

/-!
# Trace and the weighted form

The coordinates are exactly the different complex places, all real.
The sum over them is the rational algebra trace. Its weight gives the
unit pairing, multiplication supplies the edges, and the same data
give every entry of the physical average.
-/

set_option autoImplicit false
noncomputable section
namespace A57.Order.RootCode
open Matrix Finset SpectralMixing
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {C : RootCode V}
  {z : V → ℝ} (h : C.Keep z)

def qbasis : Module.Basis V ℚ C.K := Module.Basis.ofEquivFun (rationalEquiv h).symm

theorem expansion (x : C.K) (i : V) :
    x.val i = ∑ u, ((qbasis h).repr x u:ℝ)*C.point u i := by
  let f := rationalEquiv h
  have eq : ⇑((qbasis h).repr x) = f.symm x := by
    rw [← Module.Basis.equivFun_apply,qbasis,Module.Basis.equivFun_ofEquivFun]
  change x.val i = ∑ u, ((⇑((qbasis h).repr x)) u:ℝ)*C.point u i
  rw [eq,← synth_apply h]
  exact congrArg (fun a : C.K => a.val i) (f.apply_symm_apply x).symm

theorem basis_apply (u : V) : (qbasis h u).val = C.point u := by
  funext i
  rw [expansion h (qbasis h u)]
  rw [sum_eq_single u]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

theorem coordinates (x : C.K) (u v : V) :
    ((Algebra.leftMulMatrix (qbasis h) x u v):ℝ) = C.read x.val u v := by
  rw [Algebra.leftMulMatrix_apply,LinearMap.toMatrix_apply]
  change (((qbasis h).repr (x * qbasis h v) u):ℝ) = _
  rw [← C.unique_expansion (expansion h (x * qbasis h v)) u]
  change pairing C.p (C.point u) (x.val * (qbasis h v).val) = _
  rw [basis_apply h]
  rfl

include h in
theorem trace_sum (x : C.K) :
    (Algebra.trace ℚ C.K x : ℝ) = ∑ i, x.val i := by
  rw [Algebra.trace_eq_matrix_trace (qbasis h),← C.read_trace,Matrix.trace,Matrix.trace]
  simp only [Matrix.diag_apply,Rat.cast_sum,coordinates h]

def weight : C.K := ⟨C.p*C.p,weight_defined h⟩

theorem weighted (x y : C.K) :
    (Algebra.trace ℚ C.K (weight h * x * y) : ℝ) = pairing C.p x.val y.val := by
  rw [trace_sum h]
  apply sum_congr rfl
  intro i _
  change C.p i*C.p i*x.val i*y.val i = C.p i*x.val i*(C.p i*y.val i)
  ring

theorem weight_normal :
    weight h * (∑ u, qpoint h u*qpoint h u) = 1 := by
  apply Subtype.ext
  change C.K.val (weight h * (∑ u, qpoint h u*qpoint h u)) = C.K.val 1
  rw [map_mul,map_sum,map_one]
  exact C.weight_identity

include h in
theorem kept_in_K : z ∈ C.K := by
  intro u v
  have hm : C.multiplier z := h.1.nearest.1
  obtain ⟨k,he⟩ := (C.preserves z).mp hm.1 u v
  exact ⟨k,by simpa using he⟩

def energy : C.K := ⟨z,kept_in_K h⟩

theorem trace_read (u v : V) :
    (Algebra.trace ℚ C.K (weight h * energy h * qpoint h u * qpoint h v):ℝ) =
      C.read z u v := by
  rw [trace_sum h]
  apply sum_congr rfl
  intro i _
  change C.p i*C.p i*z i*C.point u i*C.point v i =
    C.p i*C.point u i*(C.p i*(z i*C.point v i))
  ring

theorem trace_average {G : SimpleGraph V} [DecidableRel G.Adj]
    (he : C.read z = G.adjMatrix ℝ) (u v : V) :
    timeAverage G u v =
      (Algebra.trace ℚ C.K ((weight h)^2 * (qpoint h u)^2 * (qpoint h v)^2) : ℝ) := by
  let F : Modes (G.adjMatrix ℝ) :=
    ⟨z,C.frame,C.orthogonal,mul_eq_one_comm.mp C.orthogonal,he.symm.trans (C.read_eq z)⟩
  have hs : F.Split := (collision_iff C.frame z).mp ((C.keep_iff z).mp h).2.2
  rw [timeAverage_eq,averageMixing,Modes.mixing_independent _ F,F.gram,Matrix.mul_apply,
    Fintype.sum_prod_type,trace_sum h]
  refine sum_congr rfl fun i _ => ?_
  simp only [transpose_apply,hs.feature_eq,ite_mul,zero_mul,Finset.sum_ite_eq,mem_univ,↓reduceIte]
  change (C.p i*C.point u i)^2 * (C.p i*C.point v i)^2 =
    (C.p i*C.p i)^2*(C.point u i)^2*(C.point v i)^2
  ring

end A57.Order.RootCode
end
