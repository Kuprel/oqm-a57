import Witness.Layouts
import Witness.Infinite

/-!
# An improved bound for every sufficiently large Hadamard factor
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset
namespace JointLift
variable {n b l t : ℕ}

open Tiles
variable {d g s k h j : ℕ}

/-- The Walsh exponent, including the two bits selecting a part. -/
def extra (b : ℕ) : ℕ := b + 2*((b+2)/3) + 10

theorem fixed (hh : Has h) (hd : 256 ∣ h) (hb : 50 ≤ b)
    (low : 2^(b-1) ≤ h) (high : h ≤ 2^b) (hj : j ≤ 3) :
    Four (h * 2^(extra b+j)) := by
  obtain ⟨I,_,_,⟨H⟩,rfl⟩ := hh
  let l := (b+2)/3
  let r := b+j
  let n := 2*l-7
  let t := b+3+j
  have hl : 2^((n+t+8)/2+4) ≤ Fintype.card I := by
    apply le_trans _ low
    exact Nat.pow_le_pow_right (by decide) (by unfold n t l; omega)
  have dimensions : extra b+j = n+12+t+2 := by unfold extra n t l; omega
  rw [dimensions]
  refine layout (n := n) (t := t) (l := l) (r := r) H hd
    (high.trans (Nat.pow_le_pow_right (by decide) ?_))
    (high.trans (Nat.pow_le_pow_right (by decide) ?_)) ?_
    (high.trans (Nat.pow_le_pow_right (by decide) ?_)) ?_ ?_ ?_ hl
  all_goals simp only [width,span,n,t,l,r]; omega

def bound (g s : ℕ) : ℕ := s + extra (g+s)

theorem rise (hh : Has (d*2^s)) (hs : s ≤ k) : Has (d*2^k) := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hs
  clear hs
  induction u with
  | zero => exact hh
  | succ u ih =>
    rw [← Nat.add_assoc,pow_succ,← mul_assoc]
    exact ih.double

/-- Doubling the Hadamard order raises the first admissible exponent
by either two or four. The four possible word lengths bridge every gap. -/
theorem interval (hh : Has (d*2^s)) (hs : 8 ≤ s) (hb : 50 ≤ g+s)
    (lo : 2^(g-1) ≤ d) (hi : d ≤ 2^g) (hk : bound g s ≤ k) :
    Four (d*2^k) := by
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction u using Nat.strong_induction_on generalizing s with
  | h u ih =>
    by_cases h : u ≤ 3
    · have ha : 256 ∣ d * 2^s := dvd_mul_of_dvd_right (pow_dvd_pow (2:ℕ) hs) _
      have hl : 2^(g+s-1) ≤ d*2^s := by
        apply le_trans _ (Nat.mul_le_mul_right _ lo)
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      have ht : d*2^s ≤ 2^(g+s) := by rw [pow_add]; exact Nat.mul_le_mul_right _ hi
      have hf := fixed hh ha hb hl ht h
      rw [mul_assoc,← pow_add,← Nat.add_assoc s] at hf
      rw [hu]
      exact hf
    · have hh' : Has (d*2^(s+1)) := rise hh (by omega)
      have hr : bound g s + 2 ≤ bound g (s+1) ∧ bound g (s+1) ≤ bound g s + 4 := by
        unfold bound extra
        omega
      exact ih (k-bound g (s+1)) (by omega) hh' (by omega) (by omega) (by omega)

theorem at_scale (hd : 0 < d) (hh : Has (d*2^s)) (hs : 8 ≤ s)
    (hb : 50 ≤ Nat.clog 2 d+s) (hk : bound (Nat.clog 2 d) s ≤ k) :
    Four (d*2^k) := by
  refine interval hh hs hb ?_ (Nat.le_pow_clog (by decide) d) hk
  by_cases he : d = 1
  · subst d
    decide
  exact (Nat.pow_pred_clog_lt_self (by decide : 1 < (2:ℕ)) (show 1 < d by omega)).le

end JointLift
end A57.Witness
end
