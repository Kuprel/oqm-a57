import A57.Spin.Counting

/-!
# Rounding the exponential bounds to arbitrary cutoffs
-/
set_option autoImplicit false
noncomputable section
namespace A57.Spin
open Finset Matrix
open scoped Classical

namespace Counting
open A57.Witness A57.Witness.JointLift
variable {t l u n : ℕ}

def threshold (t l : ℕ) := 2^(size t * max (initial t l) (size t))

theorem down (hx : threshold t l ≤ n) :
    ∃ u, initial t l ≤ u ∧ 2^(size t*u) ≤ n ∧ n ≤ 2^((size t+1)*u) := by
  have hb : 0 < size t := by unfold size; positivity
  let a := Nat.log 2 n
  let u := a / size t
  have ha : size t * max (initial t l) (size t) ≤ a := Nat.le_log_of_pow_le (by decide) hx
  have hu : max (initial t l) (size t) ≤ u := by
    apply (Nat.le_div_iff_mul_le hb).mpr
    rwa [mul_comm]
  have hn : 0 < n := lt_of_lt_of_le (by unfold threshold; positivity) hx
  obtain ⟨hu₁,hu₂⟩ := max_le_iff.mp hu
  refine ⟨u,hu₁,?_,?_⟩
  · apply le_trans _ (Nat.pow_log_le_self 2 hn.ne')
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_div_le _ _)
  · apply le_trans (Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) n).le
    apply Nat.pow_le_pow_right (by decide)
    have h : a < size t*(u+1) := Nat.lt_mul_div_succ _ hb
    change a.succ ≤ (size t+1)*u
    rw [mul_add,mul_one] at h
    rw [add_mul,one_mul]
    omega

theorem ratio {ε : ℝ} (he : 0 < ε) (h : 46 ≤ ε*t) :
    max (1-ε) 0 * ((size t:ℝ)+1) ≤ (bits t:ℝ) := by
  rw [max_mul_of_nonneg _ _ (by positivity : 0 ≤ (size t:ℝ)+1),zero_mul]
  refine max_le ?_ (by positivity)
  unfold size bits
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (t:ℝ))]

theorem compare {q : ℝ} (hq : 0 ≤ q) (he : q * ((size t:ℝ)+1) ≤ (bits t:ℝ))
    (hx : n ≤ 2^((size t+1)*u)) : (n:ℝ)^q ≤ (2:ℝ)^(bits t*u) := by
  have hp : (n:ℝ) ≤ (2:ℝ)^((size t+1)*u) := by exact_mod_cast hx
  apply le_trans (Real.rpow_le_rpow (by positivity) hp hq)
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  linarith [mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (u:ℝ))]

theorem many (ε : ℝ) (he : 0 < ε) :
    ∃ L : ℕ, ∀ l ≥ L, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ S : Finset ℕ,
      (n:ℝ)^(1-ε) ≤ (S.card:ℝ) ∧ ∀ k ∈ S, k ≤ n ∧ Achieved k (2^(l+1)) := by
  obtain ⟨t,ht⟩ := exists_nat_gt (46/ε)
  have hp : 0 < (t:ℝ) := lt_trans (by positivity) ht
  let _ : NeZero t := ⟨(by exact_mod_cast hp.ne')⟩
  have hs : 46 ≤ ε*t := by linarith [(div_lt_iff₀ he).mp ht]
  refine ⟨40+2*t,fun l hl => ⟨threshold t l,?_⟩⟩
  intro n hn
  obtain ⟨u,hu,hx,hy⟩ := down hn
  obtain ⟨S,hc,hS⟩ := popular hl hu
  refine ⟨S,?_,fun k hk => ⟨(hS k hk).1.trans hx,(hS k hk).2⟩⟩
  have hn₁ : (1:ℝ) ≤ n := by
    exact_mod_cast (show 1 ≤ n from le_trans (Nat.one_le_pow _ _ (by decide)) hx)
  refine le_trans (Real.rpow_le_rpow_of_exponent_le hn₁ (le_max_left _ 0)) ?_
  apply le_trans (compare (le_max_right _ 0) (ratio he hs) hy)
  exact_mod_cast hc

end Counting

end A57.Spin
end
