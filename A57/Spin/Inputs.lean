import A57.Spin.Scales

/-!
# Uniform scaling of a list of prescribed odd factors
-/
set_option autoImplicit false
noncomputable section
namespace A57.Spin
open Finset Matrix
open scoped Classical

open A57.Witness A57.Witness.Word A57.Witness.Double A57.Witness.Many
variable {t g l : ℕ}

open JointLift
variable {m w s d : ℕ}

theorem column_exponent (hd : Odd d) :
    ord s (((d*2^(s+1):ℕ):ℤ)/2) := by
  obtain ⟨a,ha⟩ := hd
  refine ⟨d,by omega,?_⟩
  rw [pow_succ,← mul_assoc,Nat.cast_mul]
  push_cast
  rw [Int.mul_ediv_cancel _ (by decide : (2:ℤ) ≠ 0),mul_comm]

theorem large_count (w m : ℕ) : 8 ≤ Golay.count w m := by
  have : 0 < (2:ℕ)^w := by positivity
  unfold Golay.count
  omega

theorem scaled_grid (d : Fin t → ℕ) (hd : ∀ i, Odd (d i)) (hm : ∀ i, d i ≤ 2^m)
    (hw : Golay.count w m ≤ s) (hg : 100 ≤ g) (ht : 2*t ≤ g) (hs : m+s+1 ≤ g) :
    ∃ A : ArrayData t g, A.G.volume univ = (∏ i, d i) * 2^(t*(s+1)) := by
  let f := fun i => d i * 2^(s+1)
  have hh (i) : Has (f i) := rise (multiplier w (hd i) (hm i)) (by omega)
  have hf (i) : 256 ∣ f i := dvd_mul_of_dvd_right
    (pow_dvd_pow (2:ℕ) (show 8 ≤ s+1 by have := large_count w m; omega)) _
  let G : Grid (Fin t) := ⟨f,fun i => Classical.choice (finite_matrix (hh i)),hf⟩
  have he (i) : G.h i ≤ 2^g := by
    refine (Nat.mul_le_mul_right _ (hm i)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨⟨G,hg,ht,he,s,by omega,fun i => column_exponent (hd i)⟩,?_⟩
  change (∏ i, f i) = _
  rw [show f = fun i => d i * 2^(s+1) from rfl,prod_mul_distrib,prod_const,card_univ,
    Fintype.card_fin,← pow_mul,mul_comm (s+1)]

end A57.Spin
end
