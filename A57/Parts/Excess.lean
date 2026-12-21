import A57.Triple.Data

/-!
# An integer gap for the positive eigenvalue
-/
set_option autoImplicit false
noncomputable section
namespace A57.Parts
open Finset Matrix
open scoped Classical

theorem no_excess {m a b c s : ℕ} {r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hl : b ≤ m) (hd : s ≤ m*c)
    (hs : s ≤ (m+1)*b)
    (he : r^2 = ((a:ℝ)+b)*c - (a:ℝ)*b)
    (hr : ((m:ℝ)*c-s)*(r-a-b) = (a:ℝ)*b) : False := by
  let e := m*c-s
  have he' : (e:ℝ) = (m:ℝ)*c-s := by
    unfold e
    rw [Nat.cast_sub hd,Nat.cast_mul]
  rw [← he'] at hr
  have hab : 0 < (a:ℝ)*b := by positivity
  have hpos : 0 < (e:ℝ) :=
    (Nat.cast_nonneg _).lt_of_ne (by intro h; rw [← h,zero_mul] at hr; exact hab.ne hr)
  have ht : 0 < r-a-b := pos_of_mul_pos_right (hr.trans_gt hab) hpos.le
  have rat : A57.Order.rat r := by
    refine ⟨(a:ℚ)+b+(a:ℚ)*b/e,?_⟩
    push_cast
    rw [← sub_eq_iff_eq_add',eq_div_iff hpos.ne']
    linear_combination hr
  have inr : IsIntegral ℤ r := by
    apply IsIntegral.of_pow (by decide : 0 < 2)
    rw [he]
    exact ((isIntegral_natCast a).add (isIntegral_natCast b)).mul (isIntegral_natCast c)
      |>.sub ((isIntegral_natCast a).mul (isIntegral_natCast b))
  obtain ⟨z,hz⟩ := Triple.integer_of_rat inr rat
  have gap : 1 ≤ r-a-b := by
    rw [hz] at ht ⊢
    exact_mod_cast (show (1:ℤ) ≤ z-a-b by
      have hp : (0:ℤ) < z-a-b := by exact_mod_cast ht
      omega)
  have small : (m:ℝ)*c - s ≤ (a:ℝ)*b := by
    rw [← he',← hr]
    exact le_mul_of_one_le_right hpos.le gap
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hm : (b:ℝ) ≤ m := by exact_mod_cast hl
  have hc : (a:ℝ)+b+1 < c := by
    apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ a+b)
    nlinarith [sq_le_sq₀ (show (0:ℝ) ≤ a+b+1 by positivity)
      (show 0 ≤ r by linarith) |>.mpr (by linarith)]
  have hs' : (s:ℝ) ≤ ((m:ℝ)+1)*b := by exact_mod_cast hs
  nlinarith [mul_lt_mul_of_pos_left hc (hb'.trans_le hm),mul_le_mul_of_nonneg_left hm ha'.le]

end A57.Parts
end
