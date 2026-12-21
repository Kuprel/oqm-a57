import A57.Sizes.Gram

/-!
# Two ordinary integer determinants give every rank coefficient
-/
set_option autoImplicit false
noncomputable section
namespace A57.Sizes
open Finset Matrix
open scoped Classical

open Polynomial

theorem digits (P : Polynomial ℤ) (b : ℤ) (hb : 0 < b)
    (hp : ∀ i, 0 ≤ P.coeff i ∧ P.coeff i < b) (k : ℕ) :
    P.eval b / b^k % b = P.coeff k := by
  induction k generalizing P with
  | zero =>
    have ht := congrArg (Polynomial.eval b) P.divX_mul_X_add
    rw [eval_add,eval_mul,eval_X,eval_C,add_comm] at ht
    rw [pow_zero,Int.ediv_one,← ht,Int.add_mul_emod_self_right,
      Int.emod_eq_of_lt (hp 0).1 (hp 0).2]
  | succ k ih =>
    have ht := congrArg (Polynomial.eval b) P.divX_mul_X_add
    rw [eval_add,eval_mul,eval_X,eval_C,add_comm] at ht
    rw [pow_succ',← Int.ediv_ediv_of_nonneg hb.le,← ht,Int.add_mul_ediv_right _ _ hb.ne',
      Int.ediv_eq_zero_of_lt (hp 0).1 (hp 0).2,zero_add,ih P.divX (fun i => by
        rw [coeff_divX]; exact hp (i+1)),coeff_divX]

theorem digit_base (P : Polynomial ℤ) (hp : ∀ i, 0 ≤ P.coeff i) (k : ℕ) :
    let b := P.eval 1 + 1
    P.eval b / b^k % b = P.coeff k := by
  have ht (i : ℕ) : P.coeff i ≤ P.eval 1 := by
    rw [Polynomial.eval_eq_sum_range' (show P.natDegree < P.natDegree + i + 1 by omega)]
    simp only [one_pow,mul_one]
    exact single_le_sum (f := P.coeff) (fun j _ => hp j) (mem_range.mpr (by omega))
  exact digits P _ (by linarith [hp 0,ht 0]) (fun i => ⟨hp i,by linarith [ht i]⟩) _

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

def value (M : Matrix I J ℤ) (z : ℤ) := (1 + z • (M*Mᵀ)).det

def coefficient (M : Matrix I J ℤ) (k : ℕ) : ℤ :=
  let b := value M 1 + 1
  value M b / b^k % b

def gramPoly (M : Matrix I J ℤ) : Polynomial ℤ :=
  (1 + (Polynomial.X : Polynomial ℤ) • (M * Mᵀ).map Polynomial.C).det

theorem value_eq (M : Matrix I J ℤ) (z : ℤ) : value M z = (gramPoly M).eval z := by
  rw [gramPoly,← coe_evalRingHom,RingHom.map_det]
  unfold value
  congr 1
  ext i j
  change _ = Polynomial.eval z ((1 + (Polynomial.X : Polynomial ℤ) •
      (M * Mᵀ).map Polynomial.C : Matrix I I (Polynomial ℤ)) i j)
  simp only [Matrix.add_apply,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.map_apply,eval_add,eval_mul,eval_X,eval_C]
  split <;> simp

theorem volume_int (M : Matrix I J ℤ) (k : ℕ) : 0 ≤ volume M k := by
  have ht := nonneg (M.map (Int.castRingHom ℝ)) k
  rw [← volume_map] at ht
  change 0 ≤ (↑(volume M k) : ℝ) at ht
  exact_mod_cast ht

theorem coefficient_eq (M : Matrix I J ℤ) (k : ℕ) :
    coefficient M k = volume M k := by
  have h (i : ℕ) : 0 ≤ (gramPoly M).coeff i := (volume_coeff M i) ▸ volume_int M i
  rw [coefficient,value_eq,value_eq,volume_coeff]
  exact digit_base _ h k

theorem volume_int_zero (M : Matrix I J ℤ) (k : ℕ) :
    volume M k = 0 ↔ (M.map (Int.castRingHom ℝ)).rank < k := by
  rw [← volume_zero,← volume_map]
  simp

end A57.Sizes
end
