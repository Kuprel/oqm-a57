import A57.Lift.Cross
import A57.Lift.Approx

/-!
# Recovering the squared entries modulo four
-/
set_option autoImplicit false
noncomputable section
namespace A57.Lift
open Finset Matrix
open scoped Classical

open IsLocalRing
variable {V : Type*} {R : ValuationSubring ℝ} [CharP (ResidueField R) 2]
    {x : V → R} {d : V → ℤ} {p : V}

theorem odd_at (hp : x p = 1) (hd : ∃ v, Odd (d v))
    (h : ∀ u v, (4:R) ∣ (d v:R)*x u^2-(d u:R)*x v^2) : Odd (d p) := by
  obtain ⟨v,hv⟩ := hd
  obtain ⟨k,hk⟩ := h p v
  by_contra hn
  obtain ⟨a,ha⟩ := even_iff_two_dvd.mp (Int.even_or_odd (d p) |>.resolve_right hn)
  have he := congrArg (residue R) hk
  rw [hp,ha,Int.cast_mul,Int.cast_ofNat,show (4:R) = 2*2 by norm_num] at he
  simp only [map_sub,map_mul,map_pow,map_one,two_zero,odd_residue hv] at he
  simp at he

omit [CharP (ResidueField R) 2] in
theorem square4 {r : ℤ} (hr : Odd r) : (4:R) ∣ 1 - (r:R)^2 := by
  obtain ⟨k,rfl⟩ := hr
  refine ⟨-(k:R)^2-k,?_⟩
  push_cast
  ring

theorem identify (hp : x p = 1) (hd : ∃ v, Odd (d v))
    (h : ∀ u v, (4:R) ∣ (d v:R)*x u^2-(d u:R)*x v^2) (u) :
    (4:R) ∣ x u^2 - ((d p * d u : ℤ):R) := by
  have hi := odd_at hp hd h
  have ht := h u p
  rw [hp,one_pow,mul_one] at ht
  rw [Int.cast_mul]
  convert dvd_add (dvd_mul_of_dvd_right ht (d p:R))
    (dvd_mul_of_dvd_right (square4 hi) (x u^2)) using 1
  ring

omit [CharP (ResidueField R) 2] in
theorem halve {a b : R} (h : (4:R) ∣ a^2-b^2) : (2:R) ∣ a-b := by
  obtain ⟨k,hk⟩ := h
  by_contra hn
  obtain ⟨t,ht,hr⟩ := ratio hn
  have ha : a-b ≠ 0 := fun hh => hn (hh.symm ▸ dvd_zero _)
  have eq : 1 + t*b = t^2*k := by
    apply mul_left_cancel₀ (pow_ne_zero 2 ha)
    calc
      _ = (a-b)^2 + ((a-b)*t)*(a-b)*b := by ring
      _ = ((a-b)*t)^2*k := by rw [← ht]; linear_combination hk
      _ = _ := by ring
  have he := congrArg (residue R) eq
  simp [hr] at he

end A57.Lift
end
