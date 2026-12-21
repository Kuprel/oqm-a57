import A57.Triple.Grid

/-!
# Comparing the pair and integer lower bounds with the global budget
-/
set_option autoImplicit false
noncomputable section
namespace A57.Triple
open Finset Matrix
open scoped Classical

open Signs

theorem increasing {n m : ℝ} (hn : 1 ≤ n) (hm : n ≤ m) :
    3*(n*(n-1)) ≤ 3*(m*(m-1)) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hm) (by linarith : 0 ≤ n+m-1)]

theorem margin {n k l : ℕ} (hn : 11 ≤ n) (hc : n ≤ 2*k+l+3) :
    3 * ((n:ℝ)*(n-1:ℝ)) < threshold l + 3 * (target k:ℝ) := by
  refine lt_of_le_of_lt (increasing (n := (n:ℝ)) (m := 2*k+l+3)
      (by exact_mod_cast (show 1 ≤ n by omega)) (by exact_mod_cast hc)) ?_
  unfold threshold target
  by_cases h : 4 ≤ l
  · have he : 0 ≤ (l:ℝ)-4 := sub_nonneg.mpr (by exact_mod_cast h)
    split <;> push_cast <;>
      nlinarith [sq_nonneg (2*(k:ℝ)-l),sq_nonneg ((l:ℝ)-4),pow_nonneg he 3]
  · rw [if_pos (by omega : 3 ≤ k)]
    push_cast
    interval_cases l <;> norm_num <;> nlinarith [sq_nonneg (2*(k:ℝ)-3)]

theorem exceptional_margin {n k l : ℕ} (hn : 11 ≤ n) (hc : n ≤ 2*k+l+4)
    (hs : 2 ≤ k → 13 ≤ n) :
    3 * ((n:ℝ)*(n-1:ℝ)) < threshold l + 3 * ((target k:ℝ)+4) := by
  refine lt_of_le_of_lt (increasing (n := (n:ℝ)) (m := 2*k+l+4)
      (by exact_mod_cast (show 1 ≤ n by omega)) (by exact_mod_cast hc)) ?_
  unfold threshold target
  by_cases h : 4 ≤ l
  · have he : 0 ≤ (l:ℝ)-4 := sub_nonneg.mpr (by exact_mod_cast h)
    split <;> push_cast <;>
      nlinarith [sq_nonneg (2*(k:ℝ)-l-1),sq_nonneg ((l:ℝ)-4),pow_nonneg he 3]
  · have hk : 3 ≤ k := by omega
    rw [if_pos hk]
    push_cast
    interval_cases l
    all_goals norm_num
    all_goals first
      | (have hu : (4:ℝ) ≤ k := by exact_mod_cast (show 4 ≤ k by omega)
         nlinarith [sq_nonneg ((k:ℝ)-4)])
      | (have hu : (3:ℝ) ≤ k := by exact_mod_cast hk
         nlinarith [sq_nonneg ((k:ℝ)-3)])

end A57.Triple
end
