import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Algebra.Rat

/-!
# A common reduction modulo two
-/
set_option autoImplicit false
noncomputable section
namespace A57.Parity
open Finset Matrix
open scoped Classical

open IsLocalRing

theorem place : ∃ R : ValuationSubring ℝ, CharP (ResidueField R) 2 := by
  have ha : (2 : ℝ)⁻¹ ∉ (integralClosure ℤ ℝ).toSubring := by
    intro h
    have hi : IsIntegral ℤ ((algebraMap ℚ ℝ) (2 : ℚ)⁻¹) := by
      rw [map_inv₀,map_ofNat]
      exact h
    obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp
      ((isIntegral_algebraMap_iff (algebraMap ℚ ℝ).injective).mp hi)
    have h2 : (2:ℤ) * z = 1 := by
      have he : (2:ℚ) * z = 1 := by
        rw [show (z : ℚ) = algebraMap ℤ ℚ z by simp,hz]
        norm_num
      exact_mod_cast he
    omega
  obtain ⟨R,_,hR⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn ha
  refine ⟨R,(CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr ?_⟩
  rw [← map_natCast (residue R),residue_eq_zero_iff]
  change ¬ IsUnit ((2 : ℕ) : R)
  rintro ⟨u,hu⟩
  apply hR
  have e : R.subtype u.val = 2 := by rw [hu,map_natCast]; norm_num
  rw [← e]
  have eq : (R.subtype u.val)⁻¹ = R.subtype (↑(u⁻¹) : R) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← map_mul,u.mul_inv,map_one]
  rw [eq]
  exact (↑(u⁻¹) : R).property

variable {I : Type*} [Fintype I] (R : ValuationSubring ℝ)

theorem normalize (v : I → ℝ) (hv : v ≠ 0) :
    ∃ (a : ℝ) (q : I → R), a ≠ 0 ∧ (∃ i, q i = 1) ∧ ∀ i, R.subtype (q i) * a = v i := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
  obtain ⟨i,_,hi⟩ := univ.exists_max_image (fun i => R.valuation (v i)) ⟨j,mem_univ _⟩
  have hn : v i ≠ 0 := by
    intro hz
    have h := hi j (mem_univ _)
    simp only [hz,map_zero,nonpos_iff_eq_zero,map_eq_zero] at h
    exact hj h
  choose q hq using fun k => (R.valuation_le_iff (v k) (v i)).mp (hi k (mem_univ _))
  refine ⟨v i,q,hn,⟨i,?_⟩,hq⟩
  apply R.subtype_injective
  apply mul_right_cancel₀ hn
  rw [map_one,one_mul]
  exact hq i

end A57.Parity
end
