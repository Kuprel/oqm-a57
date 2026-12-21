import Witness.Lags

/-!
# Two complementary sequences for every length 2^a 10^b
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Matrix Finset
namespace Golay
variable {d a n m k : ℕ} [NeZero d]

theorem times_ten (n : ℕ) (u v : Line d) :
    gram (blend n alpha beta u v) +
      gram (blend n (fun i => -beta (flip i)) (fun i => alpha (flip i)) u v) =
        (10:ℝ) • (gram u + gram v) := by
  ext x y
  rw [Matrix.add_apply,gram_mix,gram_mix,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
  have aa := backwards alpha alpha 1 1 (kernel n v v x y)
  have ab := backwards alpha beta 1 (-1) (kernel n v u x y)
  have ba := backwards beta alpha (-1) 1 (kernel n u v x y)
  have bb := backwards beta beta (-1) (-1) (kernel n u u x y)
  simp only [one_mul,neg_one_mul,mul_one,neg_neg] at aa ab ba bb
  have hu := parallel (kernel n u u x y)
  have hv := parallel (kernel n v v x y)
  rw [middle] at hu hv
  linarith

def Paired (d n : ℕ) [NeZero d] :=
  ∃ u v : Line d, supported 0 n u ∧ supported 0 n v ∧
    gram u + gram v = (2*(n:ℝ)) • (1 : Matrix (ZMod d) (ZMod d) ℝ)

theorem Paired.ten (h : Paired d n) (hp : 0 < n) (hd : 10*n ≤ d) : Paired d (10*n) := by
  obtain ⟨u,v,hu,hv,hg⟩ := h
  refine ⟨_,_,blend_support alpha_beta hu hv hp hd,blend_support rotated hu hv hp hd,?_⟩
  rw [times_ten,hg,smul_smul,Nat.cast_mul,Nat.cast_ofNat]
  congr 1
  ring

theorem powers (i k : ℕ) (h : 10^i*2^k ≤ d) : Paired d (10^i*2^k) := by
  induction i with
  | zero =>
    rw [pow_zero,one_mul] at h ⊢
    obtain ⟨u,v,hu,hv,hg⟩ := golay d k h
    refine ⟨u,v,hu,hv,?_⟩
    rw [hg,pow_succ,Nat.cast_pow,Nat.cast_ofNat,mul_comm]
  | succ i ih =>
    rw [pow_succ',mul_assoc] at h ⊢
    exact (ih (by omega)).ten (by positivity) h

theorem Paired.place (h : Paired d n) (hp : 0 < n) (hd : a+n*2 ≤ d) :
    Full d a (n*2) 2 := by
  obtain ⟨u,v,hu,hv,he⟩ := h
  rw [mul_two] at hd ⊢
  refine ⟨Bool,inferInstance,(fun b => if b then shift (a+n) v else shift a u),le_of_eq
    Fintype.card_bool,?_,?_⟩
  · simp only [Fintype.sum_bool,ite_true,ite_false,Bool.false_eq_true,shift_gram,add_comm (gram v),
      he,Nat.cast_add,two_mul]
  · intro w hw x
    simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
    rw [add_comm (shift _ v x * _)]
    have h1 := shifted (a := a) hu hp (by omega)
    have h2 := shifted (a := a+n) hv hp (by omega)
    apply glue (a := a) (z := x.val) (m := n) (n := n)
    · simpa [abs_mul,hw] using h1 x
    · simpa [abs_mul,hw] using h2 x

theorem factor (i k : ℕ) (hi : i < k) (h : a+2^k*5^i ≤ d) :
    Full d a (2^k*5^i) 2 := by
  obtain ⟨j,rfl⟩ : ∃ j, k = i+j+1 := ⟨k-i-1,by omega⟩
  have eq : 2^(i+j+1)*5^i = 10^i*2^j*2 := by
    rw [show (10:ℕ) = 2*5 by decide,mul_pow,pow_succ,pow_add]
    ring
  rw [eq] at h ⊢
  exact (powers i j (by omega)).place (by positivity) h

end Golay
end A57.Witness
end
