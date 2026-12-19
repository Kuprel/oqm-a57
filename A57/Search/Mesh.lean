import A57.Search.Width

/-!
# Rational magnitudes from three mesh indices

All supplied data are natural numbers. A single integer square root gives
each magnitude. The estimates include both the interpolation error and
the rounding of the square root.
-/

set_option autoImplicit false
noncomputable section
namespace A57.Search
open Finset
open scoped Classical
variable {D : ℕ}

abbrev Digit (D : ℕ) := Fin (D+1)

def ratio (i : Digit D) : ℝ := (i.val:ℝ)/D

def mixture (l r t : Digit D) := (D - t.val)*l.val + t.val*r.val

def mag (l r t : Digit D) : ℝ := ((mixture l r t).sqrt:ℝ)/D

theorem round_exists (hD : 0 < D) (B : ℕ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ B) :
    ∃ i : Fin (B*D+1), |(i.val:ℝ)/D - x| ≤ 1/(D:ℝ) := by
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  have he : ⌊x*D⌋₊ ≤ B*D := by
    apply Nat.floor_le_of_le
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right h1 hd.le
  refine ⟨⟨_,Nat.lt_succ_of_le he⟩,?_⟩
  change |(⌊x*D⌋₊:ℝ)/D - x| ≤ _
  have hl := Nat.floor_le (mul_nonneg h0 hd.le)
  have ht := Nat.lt_floor_add_one (x*D)
  rw [div_sub' hd.ne',abs_div,abs_of_pos hd]
  apply div_le_div_of_nonneg_right _ hd.le
  rw [abs_le]
  constructor <;> linarith

theorem digit_exists (hD : 0 < D) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    ∃ i : Digit D, |ratio i - x| ≤ 1/(D:ℝ) := by
  have := round_exists hD 1 h0 (by simpa using h1)
  rw [one_mul] at this
  exact this

theorem digit_unit (hD : 0 < D) (t : Digit D) : 0 ≤ ratio t ∧ ratio t ≤ 1 := by
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  exact ⟨by unfold ratio; positivity,(div_le_one hd).mpr (by exact_mod_cast Nat.le_of_lt_succ t.isLt)⟩

theorem mix_bound (l r t : Digit D) : mixture l r t ≤ D*D := by
  have ht := Nat.le_of_lt_succ t.isLt
  calc
    _ ≤ (D - t.val)*D + t.val*D := Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ l.isLt))
      (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ r.isLt))
    _ = D*D := by rw [← add_mul,Nat.sub_add_cancel ht]

theorem sqrt_bound (l r t : Digit D) : (mixture l r t).sqrt ≤ D := by
  nlinarith [Nat.sqrt_le (mixture l r t),mix_bound l r t]

theorem mag_unit (hD : 0 < D) (l r t : Digit D) : 0 ≤ mag l r t ∧ mag l r t ≤ 1 := by
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  exact ⟨by unfold mag; positivity,(div_le_one hd).mpr (by exact_mod_cast sqrt_bound l r t)⟩

theorem mix_eq (hD : 0 < D) (l r t : Digit D) :
    (mixture l r t:ℝ)/(D:ℝ)^2 = (1-ratio t)*ratio l + ratio t*ratio r := by
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  simp only [mixture,ratio,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (Nat.le_of_lt_succ t.isLt)]
  field_simp

theorem mag_error (hD : 0 < D) (l r t : Digit D) :
    |(mag l r t)^2 - ((1-ratio t)*ratio l + ratio t*ratio r)| ≤ 3*(1/(D:ℝ)) := by
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  have hd' : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hl : ((mixture l r t).sqrt:ℝ)^2 ≤ (mixture l r t:ℝ) := by
    exact_mod_cast Nat.sqrt_le' (mixture l r t)
  have hu : (mixture l r t:ℝ) < ((mixture l r t).sqrt+1:ℝ)^2 := by
    exact_mod_cast Nat.lt_succ_sqrt' (mixture l r t)
  have hs : ((mixture l r t).sqrt:ℝ) ≤ D := by exact_mod_cast sqrt_bound l r t
  rw [← mix_eq hD,mag,div_pow,← sub_div,abs_div,abs_of_pos (sq_pos_of_pos hd),
    div_le_iff₀ (sq_pos_of_pos hd),abs_le]
  constructor <;> field_simp <;> nlinarith

theorem mag_close (hD : 0 < D) {l r t : Digit D} {x y z u : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hl : |ratio l - x| ≤ 1/(D:ℝ)) (hr : |ratio r - y| ≤ 1/(D:ℝ))
    (ht : |ratio t - z| ≤ 1/(D:ℝ)) (he : u^2 = (1-z)*x+z*y) :
    (mag l r t - |u|)^2 ≤ 6*(1/(D:ℝ)) := by
  have a := mag_error hD l r t
  have b := digit_unit hD t
  have c : |(1-ratio t)*(ratio l-x)+ratio t*(ratio r-y)| ≤ 1/(D:ℝ) := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr b.2),abs_of_nonneg b.1]
    exact (add_le_add (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr b.2))
      (mul_le_mul_of_nonneg_left hr b.1)).trans_eq (by ring)
  have d : |(ratio t-z)*(y-x)| ≤ 1/(D:ℝ) := by
    rw [abs_mul]
    exact (mul_le_mul ht (show |y-x| ≤ 1 by rw [abs_le]; constructor <;> linarith)
      (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  have pos := (mag_unit hD l r t).1
  have m := abs_nonneg u
  have p : 0 ≤ 1/(D:ℝ) := by positivity
  obtain ⟨a1,a2⟩ := abs_le.mp a
  obtain ⟨c1,c2⟩ := abs_le.mp c
  obtain ⟨d1,d2⟩ := abs_le.mp d
  rcases le_total (mag l r t) |u| with h|h
  · nlinarith [mul_nonneg pos (sub_nonneg.mpr h),sq_abs u]
  · nlinarith [mul_nonneg m (sub_nonneg.mpr h),sq_abs u]

end A57.Search
end
