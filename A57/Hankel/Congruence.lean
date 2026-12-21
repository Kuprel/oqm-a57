import A57.Walk

/-!
# The commutator range under change of coordinates

A change of coordinates acts on the shift by similarity and on rank
one tensors by congruence. Only the latter is used to compare points.
-/
set_option autoImplicit false
namespace A57.Hankel
open Matrix SpectralMixing
variable {V : Type*} [Fintype V]

abbrev RealMat (V : Type*) := Matrix V V ℝ

def delta {K : Type*} [Field K] (T : Matrix V V K) :
    Matrix V V K →ₗ[K] Matrix V V K where
  toFun Y := T * Y - Y * Tᵀ
  map_add' Y Z := by rw [Matrix.mul_add,Matrix.add_mul]; abel
  map_smul' r Y := by rw [Matrix.mul_smul,Matrix.smul_mul,← smul_sub]; rfl

noncomputable section

def push (X : RealMat V) : RealMat V →ₗ[ℝ] RealMat V where
  toFun Z := X * Z * Xᵀ
  map_add' Z W := by simp only [Matrix.mul_add,Matrix.add_mul]
  map_smul' r Z := by rw [Matrix.mul_smul,Matrix.smul_mul]; rfl

theorem push_outer (X : RealMat V) (x : V → ℝ) :
    push X (vecMulVec x x) = vecMulVec (X *ᵥ x) (X *ᵥ x) := by
  change X * _ * Xᵀ = _
  rw [mul_vecMulVec,vecMulVec_mul,vecMul_transpose]

def Vanishes (T Z : RealMat V) := ∃ Y, T * Y - Y * Tᵀ = Z

theorem carry {X T A Z : RealMat V} (h : X * T = A * X) (hz : Vanishes T Z) :
    Vanishes A (push X Z) := by
  obtain ⟨Y,rfl⟩ := hz
  have ht : Tᵀ * Xᵀ = Xᵀ * Aᵀ := by rw [← transpose_mul,h,transpose_mul]
  refine ⟨X * Y * Xᵀ,?_⟩
  change _ = X * (T * Y - Y * Tᵀ) * Xᵀ
  rw [Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc X T,h]
  simp only [Matrix.mul_assoc,ht]

variable [DecidableEq V]

theorem carry_iff {X F T A : RealMat V} (h : X * T = A * X) (hi : F * X = 1) (Z : RealMat V) :
    Vanishes T Z ↔ Vanishes A (push X Z) := by
  refine ⟨carry h,fun hz => ?_⟩
  have hf : F * A = T * F := by
    calc
      _ = F * A * (X * F) := by rw [mul_eq_one_comm.mp hi,Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc,Matrix.mul_assoc F A,← h,← Matrix.mul_assoc F X,hi,one_mul]
  have hh := carry hf hz
  have he : push F (push X Z) = Z := by
    change F * (X * Z * Xᵀ) * Fᵀ = Z
    rw [Matrix.mul_assoc F,Matrix.mul_assoc,← transpose_mul,hi,transpose_one,
      Matrix.mul_one,← Matrix.mul_assoc,hi,one_mul]
  rwa [he] at hh

theorem diagonal_iff (z : V → ℝ) (Z : RealMat V) :
    Vanishes (diagonal z) Z ↔ ∀ i j, z i = z j → Z i j = 0 := by
  constructor
  · rintro ⟨Y,rfl⟩ i j he
    rw [diagonal_transpose,Matrix.sub_apply,diagonal_mul,mul_diagonal,he,mul_comm,sub_self]
  · intro h
    refine ⟨Matrix.of fun i j => Z i j / (z i - z j),?_⟩
    ext i j
    rw [diagonal_transpose,Matrix.sub_apply,diagonal_mul,mul_diagonal,of_apply,mul_comm _ (z j),
      ← sub_mul]
    by_cases he : z i = z j
    · rw [he,sub_self,zero_mul,h i j he]
    exact mul_div_cancel₀ _ (sub_ne_zero.mpr he)

theorem spectral_iff {X F T A : RealMat V} (R : Modes A)
    (h : X * T = A * X) (hi : F * X = 1) (Z : RealMat V) :
    Vanishes T Z ↔ ∀ i j, R.energy i = R.energy j →
      push (R.Qᵀ * X) Z i j = 0 := by
  have hx : (R.Qᵀ * X) * T = diagonal R.energy * (R.Qᵀ * X) := by
    rw [Matrix.mul_assoc,h,← Matrix.mul_assoc]
    conv_lhs => lhs; rhs; rw [R.decomp]
    simp only [← Matrix.mul_assoc,R.cols,one_mul]
  have hf : (F * R.Q) * (R.Qᵀ * X) = 1 := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc F,R.rows,Matrix.mul_one,hi]
  exact (carry_iff hx hf Z).trans (diagonal_iff _ _)

end
end A57.Hankel
