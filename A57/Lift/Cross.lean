import A57.Lift.Center

/-!
# Cross products of a primitive integer direction and a column of squares
-/
set_option autoImplicit false
noncomputable section
namespace A57.Lift
open Finset Matrix
open scoped Classical

open IsLocalRing
variable {V : Type*} [Fintype V] {R : ValuationSubring ℝ} {x : V → R} {d : V → ℤ}

theorem compare (hz : ∑ u, d u = 0) {b t : ℝ}
    (h : ∀ u, R.subtype (x u)^2 = b+t*d u) (u v : V) :
    (Fintype.card V:R) * ((d v:R)*x u^2-(d u:R)*x v^2) =
      ((d v:R)-d u)*(∑ w, x w^2) := by
  apply R.subtype_injective
  simp only [map_mul,map_sub,map_intCast,map_natCast,map_sum,map_pow,h,
    sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,← mul_sum,← Int.cast_sum,hz,
    Int.cast_zero]
  ring

variable [CharP (ResidueField R) 2]

theorem two_zero : residue R 2 = 0 := by
  rw [map_ofNat]
  exact_mod_cast CharP.cast_eq_zero (ResidueField R) 2

theorem odd_residue {n : ℤ} (h : Odd n) : residue R (n:R) = 1 := by
  obtain ⟨k,rfl⟩ := h
  rw [Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_one,map_add,map_mul,
    two_zero,zero_mul,zero_add,map_one]

theorem reduce {n : ℕ} (ho : Odd n) {a : R} (ha : (4:R) ∣ (n:R)*a) :
    (4:R) ∣ a := by
  have hn : IsUnit (n:R) := by
    rw [← residue_ne_zero_iff_isUnit,← Int.cast_natCast,odd_residue (by exact_mod_cast ho)]
    exact one_ne_zero
  obtain ⟨r,hr⟩ := (show (n:R) ∣ 1 from hn.dvd)
  have hm := dvd_mul_of_dvd_right ha r
  rwa [mul_left_comm,← mul_assoc,← hr,one_mul] at hm

theorem product4 (ho : Odd (Fintype.card V))
    (hz : ∑ u, d u = 0) {b t : ℝ} (h : ∀ u, R.subtype (x u)^2 = b+t*d u)
    (hm : (4:R) ∣ ∑ u, x u^2) (u v : V) :
    (4:R) ∣ (d v:R)*x u^2 - (d u:R)*x v^2 := by
  apply reduce ho
  rw [compare hz h]
  exact dvd_mul_of_dvd_right hm _

end A57.Lift
end
