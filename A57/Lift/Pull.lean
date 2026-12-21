import A57.Lift.Residue

/-!
# Pulling back divisibility to integer coefficients
-/
set_option autoImplicit false
noncomputable section
namespace A57.Lift
open Finset Matrix
open scoped Classical

open IsLocalRing Polynomial
variable {R : ValuationSubring ℝ} [CharP (ResidueField R) 2]

theorem pull_integer {k : ℕ} {a : ℤ} (h : (2:R)^k ∣ (a:R)) : (2:ℤ)^k ∣ a := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [pow_succ'] at h ⊢
    have hd : (2:ℤ) ∣ a := by
      apply even_iff_two_dvd.mp
      refine (Int.even_or_odd a).resolve_right fun ha => ?_
      obtain ⟨x,hx⟩ := h
      have he := congrArg (residue R) hx
      simp only [odd_residue ha,map_mul,two_zero,zero_mul] at he
      exact one_ne_zero he
    obtain ⟨b,rfl⟩ := hd
    rw [Int.cast_mul,Int.cast_ofNat] at h
    obtain ⟨c,hc⟩ := h
    rw [mul_assoc] at hc
    exact mul_dvd_mul_left _ (ih ⟨c,mul_left_cancel₀ (by norm_num : (2:R) ≠ 0) hc⟩)

theorem pull {k : ℕ} {p : ℤ[X]} (h : (2:R[X])^k ∣ p.map (algebraMap ℤ R)) (j : ℕ) :
    (2:ℤ)^k ∣ p.coeff j := by
  apply pull_integer (R := R)
  rw [← C_ofNat (R := R) 2,← C_pow,C_dvd_iff_dvd_coeff] at h
  simpa using h j

end A57.Lift
end
