import Witness.Twist
import Witness.Complementary

/-!
# Orthogonality from cyclic blocks

S is a sum of skew-symmetric operators. Distinct terms anticommute.
Each square is minus twice one circulant Gram matrix tensored with
the identity. Complementarity then gives (I+S)(I+S)ᵀ = d I.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness.Jordan
namespace Operators
open Matrix Finset Golay
open scoped Kronecker
variable {J V : Type} [Fintype V] [DecidableEq V]
variable {d : ℕ} [NeZero d]

def anti (A B : Mat V) : Prop := A*B+B*A = 0

omit [DecidableEq V] in
theorem antiT {A B : Mat V} (h : anti A B) : anti Aᵀ Bᵀ := by
  have e := congrArg Matrix.transpose h
  simpa only [anti,transpose_add,transpose_mul,transpose_zero,add_comm] using e

omit [DecidableEq V] in
theorem tensor_anti {A B : Mat (ZMod d)} {X Y : Mat V} (e : A*B = B*A) (h : anti X Y) :
    anti (A ⊗ₖ X) (B ⊗ₖ Y) := by
  rw [anti,← mul_kronecker_mul,← mul_kronecker_mul,e,← kronecker_add,h,kronecker_zero]

omit [DecidableEq V] in
theorem skew_anti {A B : Mat V} (h : anti A B) (k : anti A Bᵀ) :
    anti (A-Aᵀ) (B-Bᵀ) := by
  have a := antiT h
  have b := antiT k
  rw [transpose_transpose] at b
  unfold anti at *
  calc
    _ = (A*B+B*A) + (Aᵀ*Bᵀ+Bᵀ*Aᵀ) - (A*Bᵀ+Bᵀ*A) - (Aᵀ*B+B*Aᵀ) := by noncomm_ring
    _ = 0 := by rw [h,k,a,b]; simp

variable (A : Operators J V) (f : J → ZMod d → ℝ)

def term (i : J) := circulant (f i) ⊗ₖ A.U i
def skew (i : J) := A.term f i - (A.term f i)ᵀ

omit [NeZero d] in
theorem transpose_skew (i : J) : (A.skew f i)ᵀ = -A.skew f i := by
  rw [skew,transpose_sub,transpose_transpose,neg_sub]

theorem pair_skew (i j : J) (h : i ≠ j) : anti (A.skew f i) (A.skew f j) := by
  apply skew_anti
  · exact tensor_anti (circulant_mul_comm _ _) (A.pair i j h)
  · rw [term,term,transpose_pair,transpose_circulant]
    exact tensor_anti (circulant_mul_comm _ _) (A.dual i j h)

theorem diagonal (i : J) : A.skew f i * A.skew f i =
    -((2:ℝ) • (gram (f i) ⊗ₖ (1 : Mat V))) := by
  have nil : A.term f i * A.term f i = 0 := by
    rw [term,← mul_kronecker_mul,A.nil,kronecker_zero]
  have nilT : (A.term f i)ᵀ * (A.term f i)ᵀ = 0 := by
    rw [← transpose_mul,nil,transpose_zero]
  have norm : A.term f i * (A.term f i)ᵀ + (A.term f i)ᵀ * A.term f i =
      (2:ℝ) • (gram (f i) ⊗ₖ (1 : Mat V)) := by
    have e : (circulant (f i))ᵀ * circulant (f i) = gram (f i) := by
      rw [gram,transpose_circulant,circulant_mul_comm]
    rw [term,transpose_pair,← mul_kronecker_mul,← mul_kronecker_mul,e]
    change gram (f i) ⊗ₖ _ + gram (f i) ⊗ₖ _ = _
    rw [← kronecker_add,A.norm,kronecker_smul]
  rw [skew,sub_mul,mul_sub,mul_sub,nil,nilT,← norm]
  abel

theorem sum_square (s : Finset J) :
    (∑ i ∈ s, A.skew f i) * (∑ i ∈ s, A.skew f i) =
      -((2:ℝ) • ((∑ i ∈ s, gram (f i)) ⊗ₖ (1 : Mat V))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have he : A.skew f i * (∑ j ∈ s, A.skew f j) + (∑ j ∈ s, A.skew f j) * A.skew f i = 0 := by
      rw [Finset.mul_sum,Finset.sum_mul,← sum_add_distrib]
      exact sum_eq_zero fun j hj => A.pair_skew f i j (by rintro rfl; contradiction)
    rw [sum_insert hi,sum_insert hi,add_mul,mul_add,mul_add,A.diagonal,ih,add_kronecker,smul_add]
    rw [eq_neg_of_add_eq_zero_left he]
    abel

variable [Fintype J]

def op := 1 + ∑ i, A.skew f i

theorem op_ortho (m : ℕ) (hd : d = 2*m+1)
    (h : ∑ j, gram (f j) = (m:ℝ) • (1 : Mat (ZMod d))) :
    A.op f * (A.op f)ᵀ = (d:ℝ) • (1 : Mat (ZMod d × V)) := by
  have e : (∑ i, A.skew f i)ᵀ = -(∑ i, A.skew f i) := by
    rw [transpose_sum]
    simp only [transpose_skew,sum_neg_distrib]
  rw [op,transpose_add,transpose_one,e,add_mul,one_mul,mul_add,mul_one,mul_neg,A.sum_square,h,
    smul_kronecker,one_kronecker_one,smul_smul,neg_neg]
  have hd' : (d:ℝ) = 2*m+1 := by exact_mod_cast hd
  rw [hd',add_smul,one_smul]
  abel

end Operators
end A57.Witness.Jordan
end
