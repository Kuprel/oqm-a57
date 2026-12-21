import A57.Sizes.Filter

/-!
# A digit estimate with signed coefficients and arbitrary high digits
-/
set_option autoImplicit false
noncomputable section
namespace A57.Sizes
open Finset Matrix
open scoped Classical

variable {R a b c t z h h' x y u v : ℤ} {m n : ℕ}

/-- After ignoring a multiple of the next place the error is
at most h/R times the place value. -/
def Window (R : ℤ) (n : ℕ) (h x y : ℤ) : Prop :=
  ∃ q : ℤ, |x - (y+q*R)*R^n| * R ≤ h * R^n

namespace Window

theorem add (hr : 0 ≤ R) (ha : Window R n a x u) (hb : Window R n b y v) :
    Window R n (a+b) (x+y) (u+v) := by
  obtain ⟨p,hp⟩ := ha
  obtain ⟨q,hq⟩ := hb
  refine ⟨p+q,?_⟩
  rw [show x+y-(u+v+(p+q)*R)*R^n = x-(u+p*R)*R^n + (y-(v+q*R)*R^n) by ring]
  refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) hr).trans ?_
  rw [add_mul,add_mul a b]
  exact add_le_add hp hq

theorem mono (hr : 0 ≤ R) (ha : Window R n a x u) (hb : a ≤ b) :
    Window R n b x u := by
  obtain ⟨p,hp⟩ := ha
  exact ⟨p,hp.trans (mul_le_mul_of_nonneg_right hb (pow_nonneg hr _))⟩

theorem sum {I : Type*} (hr : 0 ≤ R) (s : Finset I) (H X Y : I → ℤ)
    (h : ∀ i ∈ s, Window R n (H i) (X i) (Y i)) :
    Window R n (∑ i ∈ s, H i) (∑ i ∈ s, X i) (∑ i ∈ s, Y i) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact ⟨0,by simp⟩
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact add hr (h i (mem_insert_self _ _)) (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem power (hr : 1 < R) (c : ℤ) (m n : ℕ) :
    Window R n |c| (c*R^m) (if m = n then c else 0) := by
  rcases lt_trichotomy m n with h|h|h
  · refine ⟨0,?_⟩
    rw [if_neg h.ne]
    simp only [zero_mul,add_zero,sub_zero,abs_mul,abs_pow,abs_of_pos (by omega : 0 < R)]
    rw [mul_assoc,← pow_succ]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr.le h) (abs_nonneg _)
  · subst m
    exact ⟨0,by simp; positivity⟩
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
    refine ⟨c * R^k,?_⟩
    rw [if_neg h.ne',hk,pow_add,pow_succ,
      show c*(R^n * R * R^k) = (0+c*R^k*R) * R^n by ring,sub_self,abs_zero,zero_mul]
    positivity

def read (R : ℤ) (n : ℕ) (x : ℤ) : ℤ := ((2*x + R^n) / (2*R^n)) % R

theorem exact_read (hr : 1 < R) (hw : Window R n h x y)
    (hh : 2*h < R) (hy : 0 ≤ y) (hy' : y < R) : read R n x = y := by
  obtain ⟨q,hq⟩ := hw
  have hp : 0 < R^n := by positivity
  have he : 2 * |x - (y+q*R)*R^n| < R^n := by
    apply lt_of_mul_lt_mul_right _ (by omega : 0 ≤ R)
    rw [mul_assoc]
    calc
      _ ≤ 2*(h*R^n) := by gcongr
      _ < R^n * R := by rw [← mul_assoc,mul_comm (R^n)]; exact mul_lt_mul_of_pos_right hh hp
  have hq' : (2*x+R^n)/(2*R^n) = y+q*R := by
    have ht : 0 < 2*R^n := by positivity
    refine le_antisymm (Int.lt_add_one_iff.mp ((Int.ediv_lt_iff_lt_mul ht).mpr ?_))
      ((Int.le_ediv_iff_mul_le ht).mpr ?_)
    · linarith [le_abs_self (x-(y+q*R)*R^n)]
    · linarith [neg_le_abs (x-(y+q*R)*R^n)]
  rw [read,hq',Int.add_mul_emod_self_right,Int.emod_eq_of_lt hy hy']

end Window

end A57.Sizes
end
