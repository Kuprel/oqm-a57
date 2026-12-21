import Witness.SignedSums

/-!
# The elementary divisibility arguments for double eigenvalues

The exponent in a power of two times an odd integer is unique. Odd
squares determine small magnitudes, with two bits of slack.
-/
set_option autoImplicit false
namespace A57.Witness
namespace Double

variable {x y z : ℤ} {a b : ℕ}

theorem odd_mul (hx : x % 2 = 1) (hy : y % 2 = 1) : x*y % 2 = 1 := by
  rw [Int.mul_emod,hx,hy]
  decide

theorem cancel_odd (hx : x % 2 = 1) (hd : (2:ℤ)^a ∣ x*y) : (2:ℤ)^a ∣ y := by
  induction a generalizing y with
  | zero => simp
  | succ a ih =>
    have hh := dvd_trans (dvd_pow_self (2:ℤ) (Nat.succ_ne_zero a)) hd
    have he : 2 ∣ y := by
      by_contra h
      have ho := odd_mul hx (show y % 2 = 1 by omega)
      omega
    obtain ⟨t,rfl⟩ := he
    rw [pow_succ',mul_left_comm x,(mul_dvd_mul_iff_left (by decide : (2:ℤ) ≠ 0))] at hd
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih hd)

theorem valuation_le (hx : x % 2 = 1) (e : 2^a*x = 2^b*y) : b ≤ a := by
  by_contra! h
  have hd : (2:ℤ)^(a+1) ∣ 2^a*x := by
    rw [e]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ h) _
  rw [pow_succ,mul_dvd_mul_iff_left (by positivity : (2:ℤ)^a ≠ 0)] at hd
  omega

theorem valuation (hx : x % 2 = 1) (hy : y % 2 = 1)
    (e : 2^a*x = 2^b*y) : a = b ∧ x = y := by
  have he := le_antisymm (valuation_le hy e.symm) (valuation_le hx e)
  subst b
  exact ⟨rfl,mul_left_cancel₀ (by positivity : (2:ℤ)^a ≠ 0) e⟩

theorem small_multiple (hd : x ∣ y) (hs : |y| < x) : y = 0 := by
  by_contra hn
  have h : x ∣ |y| := by
    rcases le_total 0 y with h|h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_nonpos h,dvd_neg]
      exact hd
  exact (not_le.mpr hs) (Int.le_of_dvd (abs_pos.mpr hn) h)

theorem nearly_odd (h : x % 4 = 2) (hd : (2:ℤ)^(a+2) ∣ x*y) :
    (2:ℤ)^(a+1) ∣ y := by
  obtain ⟨t,he,ht⟩ : ∃ t, x = 2*t ∧ t%2 = 1 := ⟨x/2,by omega,by omega⟩
  rw [he,mul_assoc,pow_succ',mul_dvd_mul_iff_left (by decide : (2:ℤ) ≠ 0)] at hd
  exact cancel_odd ht hd

theorem square_lift (hx : x % 2 = 1) (hy : y % 2 = 1)
    (bx : |x| < (2:ℤ)^a) (by' : |y| < (2:ℤ)^a) (d : (2:ℤ)^(a+2) ∣ x^2-y^2) :
    |x| = |y| := by
  rw [abs_lt] at bx by'
  rw [sq_sub_sq] at d
  rcases (show (x+y)%4 = 2 ∨ (x-y)%4 = 2 by omega) with h|h
  · have hl := nearly_odd h d
    have he := small_multiple hl (by rw [abs_lt,pow_succ]; omega)
    rw [sub_eq_zero.mp he]
  · rw [mul_comm] at d
    have hl := nearly_odd h d
    have he := small_multiple hl (by rw [abs_lt,pow_succ]; omega)
    rw [show x = -y by omega,abs_neg]

theorem odd_exponent (hx : x % 2 = 1) (a : ℕ) :
    ∀ t : ℤ, t^2 ≠ 2^(2*a+1)*x := by
  induction a with
  | zero =>
    intro t he
    have h : (t^2) % 4 = 0 ∨ (t^2) % 4 = 1 := by
      rw [sq,Int.mul_emod]
      have h0 : 0 ≤ t % 4 := by omega
      have h1 : t % 4 < 4 := by omega
      interval_cases t % 4 <;> decide
    norm_num at he
    omega
  | succ a ih =>
    intro t he
    rw [show 2*(a+1)+1 = 2*a+1+2 by omega,pow_add,pow_two (2:ℤ)] at he
    have ht : 2 ∣ t := by
      by_contra hn
      have ho : t % 2 = 1 := by omega
      have hs := odd_mul ho ho
      rw [← sq,he] at hs
      have he' : 2^(2*a+1)*(2*2)*x = 4*(2^(2*a+1)*x) := by ring
      rw [he'] at hs
      omega
    obtain ⟨t,rfl⟩ := ht
    apply ih t
    apply mul_left_cancel₀ (a := (4:ℤ)) (by decide)
    linear_combination he

end Double
end A57.Witness
