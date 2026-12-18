import math.MixingFamilies
import Mathlib.Analysis.InnerProductSpace.JointEigenspace

/-!
# Commuting symmetric layers

A full-dimensional family of pairwise commuting symmetric layers is the
space of diagonal multipliers in a common orthonormal basis. All definitions
used for the integer construction below are independent of this basis.
-/

set_option autoImplicit false
noncomputable section
namespace SpectralMixing.Layers
open Matrix Module Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
abbrev Space (V : Type*) := Submodule ℝ (Matrix V V ℝ)

/-- The linear parametrization in a fixed orthonormal basis. -/
def form (Q : Matrix V V ℝ) : (V → ℝ) →ₗ[ℝ] Matrix V V ℝ where
  toFun z := Q * diagonal z * Qᵀ
  map_add' x y := by
    rw [show diagonal (x+y) = diagonal x + diagonal y from (diagonal_add x y).symm,
      Matrix.mul_add, Matrix.add_mul]
  map_smul' s z := by
    simp only [diagonal_smul, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

variable {Q A : Matrix V V ℝ}
def space (Q : Matrix V V ℝ) : Space V := LinearMap.range (form Q)

theorem entry (Q : Matrix V V ℝ) (z : V → ℝ) (u v : V) :
    form Q z u v = ∑ i, Q u i * z i * Q v i := by
  change (Q * diagonal z * Qᵀ) u v = _
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, transpose_apply]

theorem atom (Q : Matrix V V ℝ) (i u v : V) :
    form Q (Pi.single i 1) u v = Q u i * Q v i := by
  simp [entry, Pi.single_apply]

theorem dimension (hq : Qᵀ * Q = 1) : finrank ℝ (space Q) = Fintype.card V := by
  have hinj : Function.Injective (form Q) := by
    intro x y he
    have e (z : V → ℝ) : Qᵀ * form Q z * Q = diagonal z := by
      change Qᵀ * (Q * diagonal z * Qᵀ) * Q = _
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hq,one_mul,Matrix.mul_assoc,hq,mul_one]
    exact diagonal_injective (by rw [← e x,he,e y])
  rw [space,LinearMap.finrank_range_of_inj hinj,finrank_pi]

structure Full (S : Space V) : Prop where
  dimension : finrank ℝ S = Fintype.card V
  symmetric : ∀ A ∈ S, A.IsSymm
  commute : ∀ A ∈ S, ∀ B ∈ S, Commute A B

theorem full_space (hq : Qᵀ * Q = 1) : Full (space Q) := by
  refine ⟨dimension hq,?_,?_⟩
  · rintro _ ⟨z,rfl⟩
    change (Q * diagonal z * Qᵀ)ᵀ = _
    rw [transpose_mul,transpose_mul,transpose_transpose,diagonal_transpose,← Matrix.mul_assoc]
    rfl
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    have mul (x y : V → ℝ) : form Q x * form Q y = Q * diagonal (fun i => x i*y i) * Qᵀ := by
      change (Q * diagonal x * Qᵀ) * (Q * diagonal y * Qᵀ) = _
      simp only [Matrix.mul_assoc,← Matrix.mul_assoc Qᵀ Q,hq,Matrix.one_mul,
        ← Matrix.mul_assoc (diagonal x) (diagonal y),diagonal_mul_diagonal]
    exact show form Q x * form Q y = form Q y * form Q x by
      rw [mul,mul,show (fun i => x i * y i) = (fun i => y i * x i) from funext fun _ => mul_comm _ _]

set_option maxHeartbeats 800000 in
private theorem joint_basis {S : Space V} (hs : Full S) :
    ∃ b : OrthonormalBasis V ℝ (EuclideanSpace ℝ V),
      ∀ A ∈ S, ∀ j, ∃ z : ℝ, A *ᵥ ⇑(b j) = z • ⇑(b j) := by
  classical
  let T := fun A : S => toEuclideanLin A.val
  have ht (A : S) : (T A).IsSymmetric :=
    isSymmetric_toEuclideanLin_iff.mpr (isHermitian_iff_isSymm.mpr (hs.symmetric _ A.property))
  have hc : Pairwise (Function.onFun Commute T) := by
    intro X Y _
    change (toLpLin 2 2 X.val).comp (toLpLin 2 2 Y.val) =
      (toLpLin 2 2 Y.val).comp (toLpLin 2 2 X.val)
    rw [← toLpLin_mul,← toLpLin_mul,(hs.commute _ X.property _ Y.property).eq]
  let W := fun χ : S → ℝ => ⨅ X, Module.End.eigenspace (T X) (χ X)
  let J := {χ : S → ℝ // W χ ≠ ⊥}
  have ho : OrthogonalFamily ℝ (fun j : J => W j.val) (fun j => (W j.val).subtypeₗᵢ) :=
    (LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces ht).comp Subtype.val_injective
  have htop : (⨆ j : J, W j.val) = ⊤ := by
    rw [iSup_ne_bot_subtype W]
    exact LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute ht hc
  have hi := ho.isInternal_iff.mpr (by rw [htop,Submodule.top_orthogonal_eq_bot])
  choose v hv hn using fun j : J => Submodule.exists_mem_ne_zero_of_ne_bot j.property
  have hl : LinearIndependent ℝ v :=
    linearIndependent_of_ne_zero_of_inner_eq_zero hn fun i j hij =>
      ho hij ⟨v i,hv i⟩ ⟨v j,hv j⟩
  let _ := hl.finite
  let _ := Fintype.ofFinite J
  let e := (Fintype.equivFin V).symm
  let b := hi.subordinateOrthonormalBasis finrank_euclideanSpace ho
  refine ⟨b.reindex e, fun A ha j => ?_⟩
  let j' := e.symm j
  let γ : J := hi.subordinateOrthonormalBasisIndex finrank_euclideanSpace j' ho
  have hj : b j' ∈ W γ.val :=
    hi.subordinateOrthonormalBasis_subordinate finrank_euclideanSpace j' ho
  have hx := Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hj ⟨A,ha⟩)
  refine ⟨γ.val ⟨A,ha⟩,?_⟩
  rw [OrthonormalBasis.reindex_apply]
  simpa only [T, toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_smul] using
    congrArg WithLp.ofLp hx

theorem Full.frame {S : Space V} (h : Full S) :
    ∃ Q : Matrix V V ℝ, Qᵀ * Q = 1 ∧ S = space Q := by
  obtain ⟨b,hb⟩ := joint_basis h
  let U : Matrix.unitaryGroup V ℝ :=
    ⟨(EuclideanSpace.basisFun V ℝ).toBasis.toMatrix b.toBasis,
     (EuclideanSpace.basisFun V ℝ).toMatrix_orthonormalBasis_mem_unitary b⟩
  let Q : Matrix V V ℝ := U
  have hq : Qᵀ * Q = 1 := by
    simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using Unitary.coe_star_mul_self U
  refine ⟨Q,hq,Submodule.eq_of_le_of_finrank_eq ?_ (h.dimension.trans (Layers.dimension hq).symm)⟩
  intro A ha
  choose z hz using hb A ha
  have hmul : A * Q = Q * diagonal z := by
    ext i j
    rw [Matrix.mul_diagonal]
    exact (congrFun (hz j) i).trans (mul_comm _ _)
  refine ⟨z,?_⟩
  change Q * diagonal z * Qᵀ = A
  rw [← hmul,Matrix.mul_assoc,mul_eq_one_comm.mp hq,mul_one]

end SpectralMixing.Layers
end
