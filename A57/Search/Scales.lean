import A57.Search.Mesh

/-!
# The ranges of the magnitude and energy grids

Use K bands. K will be fixed independently of n. The lower end of
each band is the upper end of the next one. All scales are rational.
-/

set_option autoImplicit false
noncomputable section
namespace A57.Search
open Finset
open scoped Classical

def scale (n k : ℕ) : ℝ := 1 / (n:ℝ)^(16*(k+1))

def ticks (n K : ℕ) : ℕ := n^(2*(16*(K+1))+3)

def tolerance (n k : ℕ) : ℝ := (n:ℝ)^3 * scale n (k+1)

variable {n K : ℕ} (hn : 2 ≤ n)

include hn

theorem order_real : 2 ≤ (n:ℝ) := by exact_mod_cast hn

theorem ticks_pos (K : ℕ) : 0 < ticks n K :=
  Nat.pow_pos (by omega : 0 < n)

theorem scale_pos (k : ℕ) : 0 < scale n k := by
  have h : 0 < n := by omega
  unfold scale
  positivity

theorem scale_unit (k : ℕ) : scale n k ≤ 1 :=
  one_div_le_one_div_of_le (show (0:ℝ) < 1 by norm_num)
    (one_le_pow₀ (show (1:ℝ) ≤ n by linarith [order_real hn])) |>.trans_eq (one_div_one)

theorem scale_mono {k l : ℕ} (h : k ≤ l) : scale n l ≤ scale n k := by
  have hn' : (1:ℝ) ≤ n := by linarith [order_real hn]
  apply one_div_le_one_div_of_le
  · have : 0 < n := by omega
    positivity
  · exact pow_le_pow_right₀ hn' (by omega)

theorem scale_next (k : ℕ) : scale n k = (n:ℝ)^16 * scale n (k+1) := by
  unfold scale
  have hp : 0 < n := by omega
  rw [show 16*(k+1+1) = 16+16*(k+1) by omega,pow_add]
  field_simp

theorem scale_precision {k : ℕ} (hk : k < K) :
    6 * (1/(ticks n K:ℝ)) ≤ (scale n (k+1))^2 := by
  have hp : 0 < n := by omega
  apply le_trans _ (pow_le_pow_left₀ (scale_pos hn K).le
    (scale_mono hn (show k+1 ≤ K by omega)) 2)
  rw [ticks,Nat.cast_pow,pow_add,mul_comm 2 (16*(K+1)),pow_mul,scale,div_pow]
  have ht : 6 ≤ (n:ℝ)^3 := by
    exact le_trans (by norm_num : (6:ℝ) ≤ 2^3) (pow_le_pow_left₀ (by norm_num) (order_real hn) 3)
  field_simp
  exact ht

theorem tick_le {k : ℕ} (hk : k < K) :
    1/(ticks n K:ℝ) ≤ scale n (k+1) := by
  have hc := scale_precision hn hk
  nlinarith [scale_unit hn (k+1),scale_pos hn (k+1)]

theorem scale_bound (k : ℕ) :
    (n:ℝ)^2 * scale n (k+1) ≤ 1/100 := by
  have hp : 0 < n := by omega
  have hn' : (1:ℝ) ≤ n := by linarith [order_real hn]
  have h3 : (n:ℝ)^9 ≤ (n:ℝ)^(16*(k+1+1)) :=
    pow_le_pow_right₀ hn' (by omega)
  have h7 : 100 ≤ (n:ℝ)^7 := le_trans (by norm_num : (100:ℝ) ≤ 2^7)
    (pow_le_pow_left₀ (by norm_num) (order_real hn) 7)
  unfold scale
  field_simp
  linarith [mul_le_mul_of_nonneg_left h7 (sq_nonneg (n:ℝ))]

theorem product_tolerance (k : ℕ) :
    (n:ℝ)*(4*scale n (k+1)) ≤ tolerance n k := by
  have ht : (n:ℝ)*4 ≤ (n:ℝ)^3 := by
    have h2 : 4 ≤ (n:ℝ)^2 := by nlinarith [order_real hn]
    linarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) n)]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ht (scale_pos hn _).le

theorem tolerance_small (k : ℕ) :
    1000*(n:ℝ)^3*tolerance n k ≤ scale n k := by
  have h : 1000 ≤ (n:ℝ)^10 := le_trans (by norm_num : (1000:ℝ) ≤ 2^10)
    (pow_le_pow_left₀ (by norm_num) (order_real hn) 10)
  rw [scale_next hn k,tolerance]
  linarith [mul_le_mul_of_nonneg_right h
    (mul_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 6) (scale_pos hn (k+1)).le)]

theorem product_small (k : ℕ) : (n:ℝ)*(4*scale n (k+1)) ≤ 1 := by
  have h : (n:ℝ) ≤ (n:ℝ)^2 := by nlinarith [order_real hn]
  linarith [mul_le_mul_of_nonneg_right h (scale_pos hn (k+1)).le,scale_bound hn k]

theorem fourth_bound (k : ℕ) :
    (n:ℝ)^4 * scale n (k+1) ≤ 1/100 := by
  have hp : 0 < n := by omega
  have hn' : (1:ℝ) ≤ n := by linarith [order_real hn]
  have h5 : (n:ℝ)^11 ≤ (n:ℝ)^(16*(k+1+1)) :=
    pow_le_pow_right₀ hn' (by omega)
  have h7 : 100 ≤ (n:ℝ)^7 := le_trans (by norm_num : (100:ℝ) ≤ 2^7)
    (pow_le_pow_left₀ (by norm_num) (order_real hn) 7)
  unfold scale
  field_simp
  linarith [mul_le_mul_of_nonneg_left h7 (pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 4)]

theorem entry_error {k : ℕ} (hk : k < K) :
    (n:ℝ)*(1/(ticks n K:ℝ) + (n:ℝ)^3*(4*scale n (k+1))) < 1/2 := by
  have h : (n:ℝ) ≤ (n:ℝ)^2 := by nlinarith [order_real hn]
  linarith [mul_le_mul_of_nonneg_right h (scale_pos hn (k+1)).le,scale_bound hn k,
    fourth_bound hn k,
    mul_le_mul_of_nonneg_left (tick_le hn hk) (Nat.cast_nonneg (α := ℝ) n)]

end A57.Search
end
