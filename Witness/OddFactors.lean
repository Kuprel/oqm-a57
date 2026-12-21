import Witness.SizedOrder
import Witness.Independent

/-!
# Prescribing independent odd parts at all the required lengths
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset JointLift
namespace Many
variable {r u g m n b t : ℕ}

variable {w d : ℕ}

theorem normalize_length (hd : Odd d) (hb : d ≤ 2^g) (hu : 8 ≤ u)
    (hw : Golay.count w g + 1 ≤ u) (j : ℕ) :
    ∃ s : ℕ, Has (d*2^s) ∧ 256 ∣ d*2^s ∧
      d*2^s ≤ 2^(length g u j) ∧ 2^(length g u j-1) ≤ d*2^s := by
  have h := Nat.clog_le_of_le_pow hb
  let s := length g u j - Nat.clog 2 d
  have hs : u ≤ s := by unfold s length; omega
  have ht : Nat.clog 2 d + s = length g u j := by unfold s length; omega
  refine ⟨s,rise (multiplier w hd hb) (hw.trans hs),
    dvd_mul_of_dvd_right (pow_dvd_pow (2:ℕ) (hu.trans hs)) _,?_,?_⟩
  · have hh := Nat.mul_le_mul_right (2^s) (Nat.le_pow_clog (by decide : 1 < (2:ℕ)) d)
    rwa [← pow_add,ht] at hh
  · have hl : 2^(Nat.clog 2 d-1) ≤ d := by
      by_cases he : d = 1
      · subst d
        decide
      · obtain ⟨k,hk⟩ := hd
        exact (Nat.pow_pred_clog_lt_self (by decide : 1 < (2:ℕ)) (show 1 < d by omega)).le
    apply le_trans _ (Nat.mul_le_mul_right _ hl)
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem many_factors (hr : 12 ≤ r) (hu : 10*r ≤ u)
    (hg : 32*r*u ≤ g) (hw : Golay.count w g + 1 ≤ u) :
    Factors (Axis r) g ((6*r+11)*(g+2*u)+6) := by
  intro p hp hb
  choose s hs hd high low using fun i => normalize_length (hp i) (hb i) (by omega : 8 ≤ u)
    hw (Axis.depth i)
  let G : Grid (Axis r) := {
    h := fun i => p i * 2^(s i)
    M := fun i => (finite_matrix (hs i)).some
    multiple := hd }
  have h : Sized G g u := ⟨hu,by omega,high,low⟩
  have hv : G.volume univ = (∏ i, p i)*2^(∑ i, s i) := by
    change (∏ i, p i * 2^(s i)) = _
    rw [prod_mul_distrib,prod_pow_eq_pow_sum]
  refine ⟨(∑ i, s i)+((2*r+11)*(g+2*u)+6),?_⟩
  rw [pow_add,← mul_assoc,← hv]
  exact ⟨h.top,h.order hr hg⟩

end Many
end A57.Witness
end
