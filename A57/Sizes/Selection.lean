import A57.Sizes.Window

/-!
# The selected digit is the sum over all binary points
-/
set_option autoImplicit false
noncomputable section
namespace A57.Sizes
open Finset Matrix
open scoped Classical

variable {E : Type*} [Fintype E] [DecidableEq E]
  {d k h : ℕ} {p : E → ℕ} {R : ℤ} (hp : Function.Injective p) (hr : 1 < R)

include hp hr
theorem window_term (c : ℤ) {m : E → ℕ} (hm : ∀ i, m i ≤ d) :
    Window R (target p d) (c.natAbs * (mass E d : ℤ))
      (mono c m (sample p R d) * filterNumber p R d) (total (mono c m)) := by
  rw [filter_mono p R hr,total_mono c m hm]
  let s (a : E → Fin (d+1)) := c * wt a
  have he : (∑ a, (if expo p m a = target p d then s a else 0)) =
      c * wt (complement m d) := by
    simp only [hit_iff p hp hm]
    exact Fintype.sum_ite_eq' _ _
  have ht : (∑ a, |s a|) = c.natAbs * (mass E d : ℤ) := by
    simp only [s,abs_mul,abs_of_nonneg (wt_nonneg _),← Finset.mul_sum,sum_wt,Int.natCast_natAbs]
  rw [← he,← ht]
  exact Window.sum (by omega) univ _ _ _ (fun a _ => Window.power hr (s a) _ _)

theorem window_bound {f : Fn E} (hf : Bound k h f) (hd : k ≤ d) :
    Window R (target p d) (h * (mass E d : ℤ))
      (f (sample p R d) * filterNumber p R d) (total f) := by
  induction hf with
  | term a m hm => exact window_term hp hr _ (fun i => (hm i).trans hd)
  | add hf hg ih ig =>
    rw [Nat.cast_add,add_mul _ _ (mass E d : ℤ),add_mul]
    simpa only [total,sum_add_distrib] using Window.add (by omega) (ih hd) (ig hd)
  | raise _ he hh ih =>
    exact (ih (he.trans hd)).mono (by omega) (by gcongr)

def collect (p : E → ℕ) (R : ℤ) (d : ℕ) (f : Fn E) : ℤ :=
  Window.read R (target p d) (f (sample p R d) * filterNumber p R d)

theorem collect_eq {f : Fn E} (hf : Bound d h f) (hR : 2*(h:ℤ)*mass E d < R)
    (hpos : ∀ b, 0 ≤ f (input b)) :
    collect p R d f = total f := by
  refine Window.exact_read hr (window_bound hp hr hf le_rfl)
    (by rwa [← mul_assoc]) (sum_nonneg fun i _ => hpos i) ?_
  have hu (b : E → Bool) : f (input b) ≤ (h:ℤ) :=
    (le_abs_self _).trans (hf.eval _ (fun i => by simp [input]; split <;> norm_num))
  have he : total f ≤ (2 : ℤ)^Fintype.card E * h := by
    have hh := sum_le_sum (s := univ) (fun b _ => hu b)
    simpa [total,Fintype.card_fun] using hh
  refine he.trans_lt (lt_of_le_of_lt ?_ hR)
  rw [mass,Nat.cast_pow,mul_comm _ (h : ℤ),mul_comm _ (h:ℤ),mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 2) (by omega : (2:ℤ) ≤ ↑(d+2)) _).trans
      (le_mul_of_one_le_left (by positivity) (by decide))) (by positivity)

end A57.Sizes
end
