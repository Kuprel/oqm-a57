import Witness.TenMix

/-!
# The lag calculation for block sequences
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Matrix Finset
namespace Golay
variable {d a n m k : ℕ} [NeZero d]

def series (c e : Ten → ℝ) (f : Fin 19 → ℝ) := ∑ i, ∑ j, c i * e j * f (lag i j)

theorem backwards (c e : Ten → ℝ) (s t : ℝ) (f : Fin 19 → ℝ) :
    series (fun i => s * c (flip i)) (fun j => t * e (flip j)) f =
      s*t*series e c f := by
  unfold series
  rw [sum_comm,mul_sum]
  refine Fintype.sum_equiv flip _ _ fun j => ?_
  rw [mul_sum]
  refine Fintype.sum_equiv flip _ _ fun i => ?_
  rw [lag_flip]
  ring

theorem parallel (f : Fin 19 → ℝ) :
    series alpha alpha f + series beta beta f = 10 * f 9 := by
  have he : 2*(series alpha alpha f + series beta beta f) = 20*f 9 := by
    rw [← transfer]
    simp only [series,← sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    unfold alpha beta
    ring
  linarith

def kernel (n : ℕ) (u v : Line d) (x y : ZMod d) (k : Fin 19) :=
  ∑ z, u (x-z-((k.val:ZMod d)-9)*n) * v (y-z)

theorem middle (n : ℕ) (u : Line d) (x y : ZMod d) :
    kernel n u u x y 9 = gram u x y := by
  simp [kernel,gram,mul_apply,circulant_apply]

theorem lag_sum (n : ℕ) (u v : Line d) (x y : ZMod d) (i j : Ten) :
    ∑ z, shift (i.val*n) u (x-z) * shift (j.val*n) v (y-z) = kernel n u v x y (lag i j) := by
  have hv : ((lag i j).val:ZMod d)-9 = (i.val:ZMod d)-j.val := by
    rw [lag,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_ofNat]
    abel
  unfold kernel
  rw [hv]
  refine Fintype.sum_equiv (Equiv.addRight ((j.val:ZMod d)*n)) _ _ fun z => ?_
  simp only [Equiv.coe_addRight,shift,Nat.cast_mul]
  congr 2 <;> ring

theorem shifted_product (n : ℕ) (u v : Line d) (x y : ZMod d) (c e : Ten → ℝ) :
    (∑ z, (∑ i : Ten, c i * shift (i.val*n) u (x-z)) *
      ∑ j : Ten, e j * shift (j.val*n) v (y-z)) = series c e (kernel n u v x y) := by
  simp only [series,sum_mul,mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← lag_sum,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem gram_mix (n : ℕ) (u v : Line d) (x y : ZMod d) (c e : Ten → ℝ) :
    gram (blend n c e u v) x y =
      series c c (kernel n u u x y) + series c e (kernel n u v x y) +
      (series e c (kernel n v u x y) + series e e (kernel n v v x y)) := by
  simp only [gram,mul_apply,transpose_apply,circulant_apply,blend,sum_add_distrib,add_mul,mul_add,
    shifted_product]
  abel

end Golay
end A57.Witness
end
