import A57.Sizes.Selection

/-!
# One Euclidean division counts the zeros exactly
-/
set_option autoImplicit false
noncomputable section
namespace A57.Sizes
open Finset Matrix
open scoped Classical

variable {E : Type*} [Fintype E] [DecidableEq E]

def length (E : Type*) [Fintype E] (h : ℕ) :=
  (h+1)*(Fintype.card E + 1)

def weight (h : ℕ) (f : Fn E) : Fn E :=
  fun x => ((h:ℤ) + 1 - f x) ^ length E h

theorem binomial (x : ℤ) (hx : 0 ≤ x) (n : ℕ) :
    x ^ (n+1) + ((n:ℤ)+1)*x^n ≤ (x+1) ^ (n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_right ih (show 0 ≤ x+1 by omega)
    rw [← pow_succ (x+1)] at h
    refine le_trans ?_ h
    rw [Nat.cast_succ,pow_succ,pow_succ]
    nlinarith [mul_nonneg (show (0:ℤ) ≤ n+1 by positivity) (pow_nonneg hx n)]

theorem remainder_lt (h m : ℕ) :
    (2:ℤ)^m * (h:ℤ)^((h+1)*(m+1)) < ((h:ℤ)+1)^((h+1)*(m+1)) := by
  have he : (2:ℤ) * (h:ℤ)^(h+1) ≤ ((h:ℤ)+1)^(h+1) := by
    refine le_trans ?_ (binomial h (by positivity) h)
    rw [pow_succ]
    nlinarith [pow_nonneg (show 0 ≤ (h:ℤ) by positivity) h]
  have ht := pow_le_pow_left₀ (show 0 ≤ (2:ℤ)*h^(h+1) by positivity) he (m+1)
  rw [mul_pow,← pow_mul,← pow_mul,pow_succ (2:ℤ)] at ht
  have hp : 0 < ((h:ℤ)+1)^((h+1)*(m+1)) := by positivity
  linarith

omit [DecidableEq E] in
theorem weight_nonneg {f : Fn E} {h k : ℕ} (hf : Bound k h f) (b : E → Bool) :
    0 ≤ weight h f (input b) := by
  have ht := hf.eval (input b) (fun i => by simp [input]; split <;> norm_num)
  exact pow_nonneg (by linarith [le_abs_self (f (input b))]) _

theorem weight_count {f : Fn E} {h k : ℕ} (hf : Bound k h f)
    (hz : ∀ b, 0 ≤ f (input b)) :
    total (weight h f) / ((h : ℤ)+1)^length E h =
      ((univ.filter fun b => f (input b) = 0).card : ℤ) := by
  let U := ((h : ℤ)+1)^length E h
  let Y := (h : ℤ)^length E h
  let a (b : E → Bool) : ℤ := if f (input b) = 0 then 1 else 0
  have hp : 0 < U := by unfold U; positivity
  have ht (b : E → Bool) :
      a b * U ≤ weight h f (input b) ∧ weight h f (input b) ≤ a b * U + Y := by
    have h0 := weight_nonneg hf b
    by_cases he : f (input b) = 0
    · have hy : 0 ≤ Y := by unfold Y; positivity
      simp [a,he,weight,U,hy]
    · simp only [a,he,↓reduceIte,zero_mul,zero_add]
      refine ⟨h0,pow_le_pow_left₀ ?_ ?_ _⟩
      · have h' := hf.eval (input b) (fun i => by simp [input]; split <;> norm_num)
        linarith [le_abs_self (f (input b))]
      · have := hz b
        omega
  have hlo := sum_le_sum (s := univ) (fun b _ => (ht b).1)
  have hhi := sum_le_sum (s := univ) (fun b _ => (ht b).2)
  have hy : (∑ _ : E → Bool, Y) < U := by
    simpa [Y,U,length,Fintype.card_fun] using remainder_lt h (Fintype.card E)
  rw [Finset.sum_add_distrib] at hhi
  have he : (∑ b, a b) = ((univ.filter fun b => f (input b) = 0).card : ℤ) :=
    sum_boole _ _
  rw [← Finset.sum_mul,he] at hlo hhi
  apply le_antisymm _ ((Int.le_ediv_iff_mul_le hp).mpr hlo)
  refine Int.lt_add_one_iff.mp ((Int.ediv_lt_iff_lt_mul hp).mpr ?_)
  rw [add_mul,one_mul]
  exact hhi.trans_lt (add_lt_add_right hy _)

end A57.Sizes
end
