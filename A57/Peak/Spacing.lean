import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import A57.Reducible

/-!
# Separation of proportional square classes
-/
set_option autoImplicit false
noncomputable section
namespace A57.Peak
open Finset Matrix
open scoped Classical

theorem square_integer {n : ℤ} {q : ℚ} (he : q^2 = n) : ∃ m : ℤ, m^2 = n := by
  have hi : IsIntegral ℤ q := by
    apply IsIntegral.of_pow (by decide : 0 < 2)
    rw [he]
    simpa using (isIntegral_algebraMap : IsIntegral ℤ ((algebraMap ℤ ℚ) n))
  obtain ⟨m,hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  rw [← hm] at he
  change (m:ℚ)^2 = (n:ℚ) at he
  exact ⟨m,by exact_mod_cast he⟩

theorem apart {x y q : ℤ} (hx : 2 ≤ x) (hxy : x < y)
    (he : q^2 = x*(x-1)*y*(y-1)) : 2*(x-1) < y-1 := by
  by_contra! hn
  let a := 2*x*y-x-y
  have ha : 2*(x-1)^2 ≤ a := by unfold a; nlinarith
  have ha' : 1 ≤ a := by nlinarith
  have hd : (y-x)^2 ≤ (x-1)^2 := by nlinarith
  have eq : a^2 - (2*|q|)^2 = (y-x)^2 := by
    rw [mul_pow,sq_abs]
    unfold a
    linear_combination -4 * he
  have h1 : (2*|q|)^2 < a^2 := by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hxy.ne')]
  have h2 : (a-1)^2 < (2*|q|)^2 := by nlinarith
  have ht := (sq_lt_sq₀ (by positivity) (by omega)).mp h1
  have hu := (sq_lt_sq₀ (by omega) (by positivity)).mp h2
  omega

theorem spacing {x y : ℕ} (hx : 1 < x) (hxy : x < y)
    (q : ℚ) (he : ((x:ℝ)-1) * y = ((y:ℝ)-1) * x * (q:ℝ)^2) :
    2 * (x-1) < y-1 := by
  let n : ℤ := (x:ℤ)*(x-1)*y*(y-1)
  have hs : (((y:ℚ)-1) * x * q)^2 = n := by
    apply (Rat.cast_inj (α := ℝ)).mp
    simp only [n,Rat.cast_pow,Rat.cast_mul,Rat.cast_sub,Rat.cast_natCast,Rat.cast_one,
      Int.cast_mul,Int.cast_natCast,Int.cast_sub,Int.cast_one]
    linear_combination - ((y:ℝ)-1) * x * he
  obtain ⟨m,hm⟩ := square_integer hs
  have h := apart (x := x) (y := y) (by omega) (by omega) hm
  omega

end A57.Peak
end
