import Witness.Allocation

/-!
# Bounding the contribution of the unused points
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset
namespace JointLift
variable {n b l t : ℕ}

variable {I : Type} [Fintype I] [DecidableEq I] {H : Hadamard I}

theorem reserve (n l : ℕ) :
    2 * ((2:ℤ)^n * (4 * 2^l + 1)) < 2^(n+span l) := by
  have hh : (1:ℤ) ≤ 2^l := one_le_pow₀ (by decide)
  rw [mul_left_comm,pow_add,span,show 2*(l+2) = l+l+4 by omega,pow_add,pow_add]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  nlinarith

namespace Allocation
variable (D : Allocation H n) (w : I → Word l)

theorem ordinary {f : Word (n+span l) → ℤ} (h : Fiber n (l+2) f)
    (q : Word (n+span l)) {i : I} (hi : i ≠ D.spill) :
    |weight f (D.assign w) i q| ≤ 4*2^l := by
  by_cases hu : i = H.unit
  · subst i
    rw [omitted f (D.avoids_unit w),abs_zero]
    positivity
  rw [D.absolute w i hu hi h]
  exact magnitude _ _

theorem capacity (size : Fintype.card I ≤ 2^n)
    {f : Word (n+span l) → ℤ} (h : Fiber n (l+2) f)
    (q : Word (n+span l)) (small : |fourier f q| < (2:ℤ)^n) (i : I) :
    2 * |weight f (D.assign w) i q| < 2^(n+span l) := by
  have above : (Fintype.card I : ℤ) ≤ 2^n := by exact_mod_cast size
  have ha : (1:ℤ) ≤ 2^n := one_le_pow₀ (by decide)
  apply lt_of_le_of_lt _ (reserve n l)
  gcongr 1
  by_cases hi : i = D.spill
  · subst i
    let v := univ.erase D.spill
    let y := fun i => weight f (D.assign w) i q
    have he : (∑ i ∈ v, y i) + y D.spill = fourier f q :=
      (sum_erase_add _ _ (mem_univ _)).trans (total f (D.assign w) q)
    have hb : |∑ i ∈ v, y i| ≤ 2^n * (4*2^l) := by
      calc
        _ ≤ ∑ i ∈ v, |y i| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ v, (4*2^l:ℤ) := sum_le_sum (fun i hi => D.ordinary w h q (mem_erase.mp hi).1)
        _ = (v.card:ℤ) * (4*2^l) := by rw [sum_const,nsmul_eq_mul]
        _ ≤ _ := by
          have hv : (v.card:ℤ) ≤ Fintype.card I := by exact_mod_cast card_le_univ v
          gcongr
          exact hv.trans above
    change |y _| ≤ _
    rw [show y D.spill = fourier f q - ∑ i ∈ v, y i by omega]
    linarith [abs_sub (fourier f q) (∑ i ∈ v, y i)]
  · exact (D.ordinary w h q hi).trans (by nlinarith [show 0 < (2:ℤ)^l by positivity])

end Allocation

end JointLift
end A57.Witness
end
