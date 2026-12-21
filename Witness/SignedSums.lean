import Witness.Cube

/-!
# Reading coordinates from sums of signed powers of two

The signs multiplying successive bits can depend on earlier data.
Once these signs are fixed, residues suffice to read the entire word.
-/
set_option autoImplicit false
namespace A57.Witness
open Word Finset
namespace Double
variable {n : ℕ}

def axis : {n : ℕ} → Fin n → Word n
  | 0, i => Fin.elim0 i
  | n+1, i => Fin.cases (bit true (zero n)) (fun j => bit false (axis j)) i

@[simp] theorem axis_zero : axis (0 : Fin (n+1)) = bit true (zero n) := by
  rw [axis,Fin.cases_zero]

@[simp] theorem axis_next (i : Fin n) : axis i.succ = bit false (axis i) := by
  rw [axis,Fin.cases_succ]

@[simp] theorem axis_ne (i : Fin n) : axis i ≠ zero n := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp [zero]
    | succ i => simp [zero,ih]

theorem axis_inj : Function.Injective (axis (n := n)) := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    intro i j e
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [ih.eq_iff] at e ⊢
    exact e

theorem phase_axes {u v : Word n}
    (e : ∀ i : Fin n, char u (axis i) = char v (axis i)) : u = v := by
  induction u with
  | nil => cases v; rfl
  | bit a u ih =>
    cases v with
    | bit b v =>
      have h := e 0
      have he : a = b := by cases a <;> cases b <;> simp [char,sign] at h ⊢
      have hu : u = v := ih (fun i => by simpa [char,sign] using e i.succ)
      rw [he,hu]

def weighted (f : Fin n → ℤ) := ∑ i, (2:ℤ)^i.val * f i

theorem weighted_step (f : Fin (n+1) → ℤ) :
    weighted f = f 0 + 2*weighted (fun i : Fin n => f i.succ) := by
  rw [weighted,Fin.sum_univ_succ,weighted,mul_sum]
  simp only [Fin.val_zero,pow_zero,one_mul,Fin.val_succ,pow_succ',mul_assoc]

theorem unit_cases {x : ℤ} (h : |x| = 1) : x = 1 ∨ x = -1 := by
  exact (abs_eq (by decide : (0:ℤ) ≤ 1)).mp h

theorem weighted_odd (f : Fin (n+1) → ℤ) (hf : ∀ i, |f i| = 1) :
    weighted f % 2 = 1 := by
  rw [weighted_step]
  rcases unit_cases (hf 0) with h|h <;> omega

theorem weighted_even {f g : Fin n → ℤ} (hf : ∀ i, |f i| = 1) (hg : ∀ i, |g i| = 1) :
    (weighted f - weighted g) % 2 = 0 := by
  cases n with
  | zero => simp [weighted]
  | succ n => have := weighted_odd f hf; have := weighted_odd g hg; omega

theorem weighted_eq {f g : Fin n → ℤ} (hf : ∀ i, |f i| = 1) (hg : ∀ i, |g i| = 1)
    (e : (2:ℤ)^(n+1) ∣ weighted f - weighted g) : f = g := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    let a := fun i : Fin n => f i.succ
    let b := fun i : Fin n => g i.succ
    have ha : ∀ i, |a i| = 1 := fun i => hf i.succ
    have hb : ∀ i, |b i| = 1 := fun i => hg i.succ
    have h4 := dvd_trans (pow_dvd_pow (2:ℤ) (show 2 ≤ n+1+1 by omega)) e
    rw [weighted_step,weighted_step g] at h4 e
    have h0 : f 0 = g 0 := by
      have h := weighted_even ha hb
      have := unit_cases (hf 0)
      have := unit_cases (hg 0)
      change (2:ℤ)^2 ∣ (f 0+2*weighted a) - (g 0+2*weighted b) at h4
      norm_num at h4
      omega
    rw [h0,add_sub_add_left_eq_sub,← mul_sub,pow_succ'] at e
    have ht := ih ha hb ((mul_dvd_mul_iff_left (show (2:ℤ) ≠ 0 by decide)).mp e)
    funext i
    cases i using Fin.cases with
    | zero => exact h0
    | succ i => exact congrFun ht i

def read (s : Fin n → ℤ) (u : Word n) := weighted fun i => s i * char u (axis i)

theorem read_eq {s : Fin n → ℤ} (hs : ∀ i, |s i| = 1) {u v : Word n}
    (h : (2:ℤ)^(n+1) ∣ read s u - read s v) : u = v := by
  have ha (w : Word n) (i : Fin n) : |s i * char w (axis i)| = 1 := by
    rw [abs_mul,hs,char_abs,mul_one]
  have he := weighted_eq (ha u) (ha v) h
  apply phase_axes
  intro i
  have hn : s i ≠ 0 := by have := unit_cases (hs i); omega
  exact mul_left_cancel₀ hn (congrFun he i)

end Double
end A57.Witness
