import A57.Sizes.Radix

/-!
# An integer filter for sums over all binary inputs
-/
set_option autoImplicit false
noncomputable section
namespace A57.Sizes
open Finset Matrix
open scoped Classical

variable {E : Type*} [Fintype E] [DecidableEq E]
  {d : ℕ} (p : E → ℕ) (R : ℤ)

/-- The one input at which to evaluate the expression. -/
def sample (d : ℕ) (i : E) : ℤ := R ^ place p d i

def strip (d : ℕ) (z : ℤ) := (z^(d+1)-1) / (z-1) + z^d

def filterNumber (d : ℕ) := ∏ i, strip d (sample p R d i)

def wt (a : E → Fin (d+1)) : ℤ :=
  ∏ i, if (a i).val = d then 2 else 1

def input (b : E → Bool) : E → ℤ := fun i => if b i then 1 else 0

def total (f : Fn E) : ℤ := ∑ b : E → Bool, f (input b)

def mass (E : Type*) [Fintype E] (d : ℕ) := (d+2)^(Fintype.card E)

omit [Fintype E] [DecidableEq E] in
theorem gt_one (h : 1 < R) (i : E) : 1 < sample p R d i :=
  one_lt_pow₀ h (by unfold place; positivity)

theorem strip_eq (z : ℤ) (h : 1 < z) (d : ℕ) :
    strip d z = ∑ a : Fin (d+1), z ^ a.val * (if a.val = d then 2 else 1) := by
  have hd : (z^(d+1)-1) / (z-1) = ∑ a : Fin (d+1), z ^ a.val := by
    rw [Fin.sum_univ_eq_sum_range (fun i => z^i)]
    exact Int.ediv_eq_of_eq_mul_left (by omega) (geom_sum_mul z _).symm
  have hs := Fintype.sum_ite_eq' (Fin.last d) (fun a : Fin (d+1) => z ^ a.val)
  rw [Fin.val_last] at hs
  rw [strip,hd,← hs,← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  simp only [show a = Fin.last d ↔ a.val = d from Fin.ext_iff]
  split <;> ring

omit [DecidableEq E] in
theorem wt_nonneg (a : E → Fin (d+1)) : 0 ≤ wt a := by
  exact prod_nonneg fun i _ => by split <;> norm_num

theorem sum_wt : (∑ a : E → Fin (d+1), wt a) = (mass E d : ℤ) := by
  have h : (∑ a : Fin (d+1), (if a.val = d then (2:ℤ) else 1)) = (d:ℤ)+2 := by
    have h (a : Fin (d+1)) : (if a.val = d then (2:ℤ) else 1) =
        1 + if a = Fin.last d then 1 else 0 := by
      simp only [show a = Fin.last d ↔ a.val = d from Fin.ext_iff]
      split <;> norm_num
    simp only [h,sum_add_distrib]
    simp
    ring
  have ht := Fintype.prod_sum (fun (_ : E) (a : Fin (d+1)) => if a.val = d then (2:ℤ) else 1)
  simp only [h,prod_const,card_univ] at ht
  rw [mass,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat]
  exact ht.symm

theorem filter_mono (hr : 1 < R) (c : ℤ) (m : E → ℕ) :
    mono c m (sample p R d) * filterNumber p R d =
      ∑ a : E → Fin (d+1), (c * wt a) * R ^ expo p m a := by
  unfold filterNumber
  simp only [strip_eq _ (gt_one p R hr _) d]
  rw [Fintype.prod_sum,Finset.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  simp only [mono,sample,wt,expo,← pow_mul,← prod_pow_eq_pow_sum,prod_mul_distrib,
    mul_add,pow_add]
  ring

theorem total_mono (c : ℤ) (m : E → ℕ) (hm : ∀ i, m i ≤ d) :
    total (mono c m) = c * wt (complement m d) := by
  have h (i : E) : (∑ b : Bool, (if b then 1 else (0 : ℤ)) ^ m i) =
      if (complement m d i).val = d then 2 else 1 := by
    by_cases e : m i = 0
    · simp [e,complement]
    by_cases hd : d = 0
    · have := hm i
      omega
    have hlt : d - m i ≠ d := by omega
    simp [complement,e,hlt]
  rw [total,wt]
  simp only [mono,input,← Finset.mul_sum]
  congr 1
  exact (Fintype.prod_sum (fun (i : E) (b : Bool) => (if b then 1 else (0:ℤ)) ^ m i)).symm.trans
    (prod_congr rfl fun i _ => h i)

end A57.Sizes
end
