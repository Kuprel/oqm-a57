import A57.Gap.Ranges
import A57.Gap.Ratio

/-!
# Reading a quadratic from its discounted entry

Simultaneous reflection makes both diagonals even. The trace records
the reflection, and keeping h in the rounded case recovers the actual
discriminant, even when the table uses only the index three.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Gap
open A57.Signs

def reflect (m x : ℤ) := if Even m then x else -1-x
def center (m : ℤ) (t : Tag) := if Even m then t.tr else -2-t.tr

theorem reflected {m x : ℤ} (h : Even (x-m)) : Even (reflect m x) := by
  rw [reflect]
  simp only [Int.even_iff] at *
  split <;> omega

theorem undo (m x y : ℤ) (d h : ℕ) :
    center m (key d (reflect m x) (reflect m y) h) = x+y := by
  simp only [center,reflect,key]
  split <;> ring

theorem abs_sq (x : ℤ) : ((x.natAbs:ℝ)^2) = (x:ℝ)^2 := by
  simpa only [Int.cast_pow,Int.cast_natCast] using
    congrArg (fun z : ℤ => (z:ℝ)) (Int.natAbs_sq x)

theorem odd_shift (m x : ℤ) :
    ((2*reflect m x+1).natAbs:ℝ)^2 = cost x := by
  rw [abs_sq,cost,reflect]
  split <;> push_cast <;> ring

theorem price_eq (m x y : ℤ) (d h : ℕ) :
    (price d (reflect m x) (reflect m y) h:ℝ) =
    ((base d:ℝ)+extra d)*(cost x + cost y) + 8*base d*d*(h:ℝ)^2 := by
  simp only [price,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,odd_shift]

def radius (u : ℕ) (t : Tag) : ℝ :=
  t.disc+4*((u:ℝ)-(min u 3:ℕ))*t.keep^2

theorem radius_eq (u : ℕ) (m x y : ℤ) (h : ℕ) :
    radius u (key (min u 3) (reflect m x) (reflect m y) h) =
    ((x:ℝ)-y)^2+4*u*(h:ℝ)^2 := by
  simp only [radius,key,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,abs_sq,
    Int.cast_sub,reflect]
  rcases le_or_gt 3 u with hu|hu
  · rw [min_eq_right hu,if_pos rfl]
    split <;> push_cast <;> ring
  · rw [min_eq_left hu.le,if_neg hu.ne]
    split <;> push_cast <;> ring

def Fits (u : ℕ) (m : ℤ) (θ : ℝ) (t : Tag) : Prop :=
  (0 < 2*θ-center m t) ∧ (2*θ-(center m t:ℝ))^2 = radius u t

theorem Fits.unique {u : ℕ} {m : ℤ} {θ φ : ℝ} {t : Tag}
    (h : Fits u m θ t) (k : Fits u m φ t) : θ = φ := by
  have he := (sq_eq_sq₀ h.1.le k.1.le).mp (h.2.trans k.2.symm)
  linarith

theorem Fits.nonsquare {u : ℕ} {m : ℤ} {θ : ℝ} {t : Tag} (h : Fits u m θ t)
    (hn : ∀ q : ℚ, θ ≠ q) :
    min u 3 = 3 ∨ t.disc.sqrt ^ 2 ≠ t.disc := by
  by_cases hu : 3 ≤ u
  · exact Or.inl (min_eq_right hu)
  right
  intro he
  have hh := h.2
  simp only [radius,min_eq_left (le_of_not_ge hu),sub_self,mul_zero,zero_mul,add_zero] at hh
  have he' : (t.disc.sqrt:ℝ)^2 = t.disc := by exact_mod_cast he
  have k := (sq_eq_sq₀ h.1.le (Nat.cast_nonneg _)).mp (hh.trans he'.symm)
  apply hn (((center m t:ℚ)+t.disc.sqrt)/2)
  push_cast
  linarith

end A57.Gap
end
