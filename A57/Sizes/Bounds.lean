import A57.Sizes.Gram

/-!
# Degree and coefficient bounds for integer expressions
-/
set_option autoImplicit false
noncomputable section
namespace A57.Sizes
open Finset Matrix
open scoped Classical

variable {E : Type*} [Fintype E]

abbrev Fn (E : Type*) := (E → ℤ) → ℤ

def mono (a : ℤ) (m : E → ℕ) : Fn E :=
  fun x => a * ∏ i, x i ^ m i

/-- The bound on the degree applies separately to each variable.
The second bound controls the sum of the absolute coefficients
even if equal monomials have yet to be collected. -/
inductive Bound : ℕ → ℕ → Fn E → Prop where
  | term {d : ℕ} (a : ℤ) (m : E → ℕ) (hm : ∀ i, m i ≤ d) :
      Bound d a.natAbs (mono a m)
  | add {d h k : ℕ} {f g : Fn E} (hf : Bound d h f) (hg : Bound d k g) :
      Bound d (h+k) (fun x => f x + g x)
  | raise {d e h k : ℕ} {f : Fn E} (hf : Bound d h f) (hd : d ≤ e) (hh : h ≤ k) :
      Bound e k f

namespace Bound
variable {d e h k : ℕ} {f g : Fn E}

theorem const (a : ℤ) : Bound 0 a.natAbs (E := E) (fun _ => a) := by
  have he : mono a (fun _ : E => 0) = (fun _ => a) := by funext x; simp [mono]
  rw [← he]
  exact term a _ (fun _ => le_rfl)

theorem var [DecidableEq E] (i : E) : Bound 1 1 (fun x => x i) := by
  have he : mono 1 (fun j : E => if j = i then 1 else 0) = (fun x => x i) := by
    funext x
    simp [mono]
  rw [← he]
  exact term 1 _ (fun j => by split <;> omega)

theorem mul_term (a : ℤ) (m : E → ℕ) (hm : ∀ i, m i ≤ e) (hf : Bound d h f) :
    Bound (d+e) (h*a.natAbs) (fun x => f x * mono a m x) := by
  induction hf with
  | term b n hn =>
    have he : (fun x => mono b n x * mono a m x) = mono (b*a) (fun i => n i + m i) := by
      funext x
      simp only [mono,pow_add,prod_mul_distrib]
      ring
    rw [he,← Int.natAbs_mul]
    exact term _ _ (fun i => Nat.add_le_add (hn i) (hm i))
  | add hf hg ih ig =>
    simp only [add_mul]
    exact ih.add ig
  | raise _ hd hh ih =>
    exact ih.raise (Nat.add_le_add_right hd _) (Nat.mul_le_mul_right _ hh)

theorem mul (hf : Bound d h f) (hg : Bound e k g) :
    Bound (d+e) (h*k) (fun x => f x * g x) := by
  induction hg with
  | term a m hm => exact hf.mul_term a m hm
  | add hf hg ih ig =>
    simp only [mul_add]
    exact ih.add ig
  | raise _ hd hh ih =>
    exact ih.raise (Nat.add_le_add_left hd _) (Nat.mul_le_mul_left _ hh)

theorem neg (hf : Bound d h f) : Bound d h (fun x => -f x) := by
  simpa using (const (-1)).mul hf

theorem sub (hf : Bound d h f) (hg : Bound d k g) :
    Bound d (h+k) (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem pow (hf : Bound d h f) (n : ℕ) : Bound (d*n) (h^n) (fun x => f x ^ n) := by
  induction n with
  | zero => simpa using (const 1 (E := E))
  | succ n ih =>
    simp only [Nat.mul_succ,pow_succ]
    exact ih.mul hf

theorem eval (hf : Bound d h f) (x : E → ℤ) (hx : ∀ i, |x i| ≤ 1) : |f x| ≤ (h : ℤ) := by
  induction hf with
  | term a m hm =>
    rw [mono,abs_mul,Finset.abs_prod,Int.natCast_natAbs]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    exact prod_le_one (fun i _ => abs_nonneg _) fun i _ => by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (hx i)
  | add _ _ ih ig =>
    rw [Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add ih ig)
  | raise _ _ hh ih => exact ih.trans (by exact_mod_cast hh)

end Bound

end A57.Sizes
end
