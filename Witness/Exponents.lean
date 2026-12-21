import Witness.Distinct

/-!
# The asymptotic ratio and rounding to arbitrary order cutoffs
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset JointLift
namespace Many
variable {r u g m n b t : ℕ}

theorem ratio {ε : ℝ} (he : 0 < ε) (hr : 12 ≤ r) (h : 2 ≤ ε*r) :
    max (2/3-ε) 0 * ((budget r:ℝ)+1) ≤ (yieldBits r:ℝ) := by
  rw [max_mul_of_nonneg _ _ (by positivity : 0 ≤ (budget r:ℝ)+1),zero_mul]
  refine max_le ?_ (by positivity)
  have hh : 12 ≤ (r:ℝ) := by exact_mod_cast hr
  unfold budget yieldBits
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  push_cast [Nat.cast_sub (by omega : 1 ≤ 32*r)]
  nlinarith [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (r:ℝ))]

def threshold (r : ℕ) := 2^(budget r * max (start r) (budget r+6) + 6)

theorem round_down (hx : threshold r ≤ n) :
    ∃ u, start r ≤ u ∧ 2^(budget r*u+6) ≤ n ∧ n ≤ 2^((budget r+1)*u) := by
  have hb := room r
  let a := Nat.log 2 n
  let u := (a-6)/budget r
  have ha : budget r * max (start r) (budget r+6) + 6 ≤ a :=
    Nat.le_log_of_pow_le (by decide) hx
  have hu : max (start r) (budget r+6) ≤ u := by
    apply (Nat.le_div_iff_mul_le hb).mpr
    rw [mul_comm]
    omega
  have hn : 0 < n := lt_of_lt_of_le (by unfold threshold; positivity) hx
  obtain ⟨hu₁,hu₂⟩ := max_le_iff.mp hu
  refine ⟨u,hu₁,?_,?_⟩
  · apply le_trans _ (Nat.pow_log_le_self 2 hn.ne')
    apply Nat.pow_le_pow_right (by decide)
    have h : budget r * u ≤ a-6 := Nat.mul_div_le _ _
    change budget r*u+6 ≤ a
    omega
  · apply le_trans (Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) n).le
    apply Nat.pow_le_pow_right (by decide)
    have h : a-6 < budget r*(u+1) := Nat.lt_mul_div_succ _ hb
    change a.succ ≤ (budget r+1)*u
    rw [mul_add,mul_one] at h
    rw [add_mul,one_mul]
    omega

theorem compare_order {q : ℝ} (hq : 0 ≤ q) (he : q * ((budget r:ℝ)+1) ≤ (yieldBits r:ℝ))
    (hx : n ≤ 2^((budget r+1)*u)) : (n:ℝ)^q ≤ (2:ℝ)^(yieldBits r*u) := by
  have hp : (n:ℝ) ≤ (2:ℝ)^((budget r+1)*u) := by exact_mod_cast hx
  apply le_trans (Real.rpow_le_rpow (by positivity) hp hq)
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  linarith [mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (u:ℝ))]

theorem many (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ s : Finset ℕ,
      (n:ℝ)^(2/3-ε) ≤ (s.card:ℝ) ∧ ∀ k ∈ s, k ≤ n ∧ Four k := by
  obtain ⟨r,hr⟩ := exists_nat_gt (2/ε)
  let a := max 12 r
  have ha : 12 ≤ a := le_max_left _ _
  have ht : 2 ≤ ε*a := by
    have h₁ : (r:ℝ) ≤ a := by exact_mod_cast (show r ≤ a from le_max_right _ _)
    linarith [(div_lt_iff₀ he).mp hr,mul_le_mul_of_nonneg_left h₁ he.le]
  refine ⟨threshold a,?_⟩
  intro n hn
  obtain ⟨u,hu,hx,hy⟩ := round_down hn
  obtain ⟨s,hc,hs⟩ := distinct ha hu
  refine ⟨s,?_,fun k hk => ⟨(hs k hk).1.trans hx,(hs k hk).2⟩⟩
  have hn₁ : (1:ℝ) ≤ n := by
    exact_mod_cast (show 1 ≤ n from le_trans (Nat.one_le_pow _ _ (by decide)) hx)
  refine le_trans (Real.rpow_le_rpow_of_exponent_le hn₁ (le_max_left _ 0)) ?_
  apply le_trans (compare_order (le_max_right _ 0) (ratio he ha ht) hy)
  exact_mod_cast hc

end Many
end A57.Witness
end
