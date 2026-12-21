import A57.Parity

/-!
# Squares and divisibility at a place above two
-/
set_option autoImplicit false
noncomputable section
namespace A57.Lift
open Finset Matrix
open scoped Classical

open IsLocalRing

variable {R : ValuationSubring ℝ} {a b : R}

theorem divides (a b : R) : a ∣ b ↔ R.valuation b.val ≤ R.valuation a.val := by
  rw [R.valuation_le_iff]
  constructor
  · rintro ⟨r,rfl⟩
    exact ⟨r,show R.subtype r * R.subtype a = R.subtype (a*r) by rw [map_mul,mul_comm]⟩
  · rintro ⟨r,h⟩
    refine ⟨r,R.subtype_injective ?_⟩
    rw [map_mul,mul_comm]
    exact h.symm

theorem ratio (ha : ¬ (2 : R) ∣ a) :
    ∃ t : R, 2 = a*t ∧ residue R t = 0 := by
  obtain ⟨t,ht⟩ := (divides a 2).mpr (le_of_not_ge (mt (divides 2 a).mpr ha))
  refine ⟨t,ht,?_⟩
  by_contra hh
  have hu := (residue_ne_zero_iff_isUnit t).mp hh
  apply ha
  rw [ht,mul_comm,hu.mul_left_dvd]

theorem sqrt_mem (x : ℝ) (hx : x^2 ∈ R) : x ∈ R := by
  rcases R.mem_or_inv_mem x with h|h
  · exact h
  by_cases hn : x = 0
  · rw [hn]; exact R.zero_mem
  simpa only [sq,mul_assoc,mul_inv_cancel₀ hn,mul_one] using R.mul_mem _ _ hx h

theorem root (a : R) (h : 0 ≤ R.subtype a) : ∃ r : R, r^2 = a := by
  have he := Real.sq_sqrt h
  have hm := sqrt_mem (R := R) _ (show (Real.sqrt (R.subtype a))^2 ∈ R by
    rw [he]; exact a.property)
  refine ⟨⟨_,hm⟩,R.subtype_injective ?_⟩
  rw [map_pow]
  exact he

theorem approx (a : R) : ∃ r s : R, a = r^2 + 4*s := by
  rcases le_total 0 (R.subtype a) with h|h
  · obtain ⟨r,hr⟩ := root a h
    exact ⟨r,0,by rw [hr,mul_zero,add_zero]⟩
  obtain ⟨r,hr⟩ := root (-3*a) (by rw [map_mul,map_neg,map_ofNat]; linarith)
  exact ⟨r,a,by rw [hr]; ring⟩

end A57.Lift
end
