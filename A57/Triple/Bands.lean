import A57.Signs.Costs
import Mathlib.Analysis.Real.Sqrt

/-!
# Number the disjoint intervals for the radii
-/
set_option autoImplicit false
noncomputable section
namespace A57.Triple
open Finset Matrix
open scoped Classical

def band (x : ℝ) := ⌊(x/Real.sqrt 2-1)/2⌋₊

theorem lower_sqrt {x : ℝ} (hp : 0 ≤ x) (hx : 2 ≤ x^2) : Real.sqrt 2 ≤ x :=
  (Real.sqrt_le_iff).mpr ⟨hp,hx⟩

theorem lower_band {x : ℝ} (hp : 0 ≤ x) (hx : 2 ≤ x^2) :
    (2*(band x:ℝ)+1) * Real.sqrt 2 ≤ x := by
  have hn : 0 < Real.sqrt 2 := by positivity
  have ht := (le_div_iff₀ hn).mpr (by simpa using lower_sqrt hp hx :
    1 * Real.sqrt 2 ≤ x)
  have he := Nat.floor_le (by linarith : 0 ≤ (x/Real.sqrt 2 - 1)/2)
  rw [← le_div_iff₀ hn]
  unfold band
  linarith

theorem band_bound {x : ℝ} (hp : 0 ≤ x) (hx : 2 ≤ x^2) :
    2*(2*(band x:ℝ)+1)^2 ≤ x^2 := by
  have he := pow_le_pow_left₀ (by positivity) (lower_band hp hx) 2
  rwa [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),mul_comm] at he

theorem upper_band (x : ℝ) : x < (2*(band x:ℝ)+3) * Real.sqrt 2 := by
  have he := Nat.lt_floor_add_one ((x/Real.sqrt 2-1)/2)
  rw [← div_lt_iff₀ (by positivity : 0 < Real.sqrt 2)]
  unfold band
  linarith

theorem band_close {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : 2 ≤ x^2)
    (hy' : 2 ≤ y^2) (he : band x = band y) : (x-y)^2 < 8 := by
  have hxl := lower_band hx hx'
  have hyl := lower_band hy hy'
  have hxu := upper_band x
  have hyu := upper_band y
  rw [he] at hxl hxu
  have hl : 0 < 2*Real.sqrt 2 - (x-y) := by linarith
  have hu : 0 < 2*Real.sqrt 2 + (x-y) := by linarith
  nlinarith [mul_pos hl hu,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

end A57.Triple
end
