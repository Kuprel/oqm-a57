import A57.Triple.Mate

/-!
# Every irrational conjugate pair makes a positive contribution
-/
set_option autoImplicit false
noncomputable section
namespace A57.Triple
open Finset Matrix
open scoped Classical

open SpectralMixing A57.Order A57.Order.RootCode A57.Peak
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem square_lower {x : ℝ} (hr : ¬rat x) (hw : whole (x^2)) : 2 ≤ x^2 := by
  obtain ⟨n,hn⟩ := hw
  have h0 : 0 ≤ n := by exact_mod_cast hn ▸ sq_nonneg x
  by_contra! hh
  rw [hn] at hh
  have hb : n < 2 := by exact_mod_cast hh
  apply hr
  interval_cases n
  · rw [Int.cast_zero] at hn
    rw [eq_zero_of_pow_eq_zero hn]
    exact rat_zero
  · rw [Int.cast_one] at hn
    rcases sq_eq_one_iff.mp hn with e|e
    · rw [e]; exact rat_one
    · exact ⟨-1,by simpa using e⟩

namespace Frame
open A57.Signs
variable (D : Frame G) {i : V}

theorem not_rat (hi : ¬whole (D.z i)) : ¬rat (D.z i) :=
  fun hr => hi (integer_of_rat (D.integral i) hr)

theorem pair_gap (hi : ¬whole (D.z i)) : 2 ≤ (D.z i - D.z (D.mate i)) ^ 2 := by
  have ht := D.trace_pair hi
  apply square_lower
  · intro hd
    apply D.not_rat hi
    have h2 : rat (2:ℝ) := ⟨2,by norm_num⟩
    convert (ht.add hd).div h2 using 1
    ring
  apply integer_of_rat (((D.integral i).sub (D.integral (D.mate i))).pow 2)
  have hs := D.sum_power hi 2
  convert (hs.add hs).sub (ht.mul ht) using 1
  ring

theorem charge (hi : ¬whole (D.z i)) :
    4 ≤ cost (D.z i) + cost (D.z (D.mate i)) := by
  unfold cost
  nlinarith [D.pair_gap hi,sq_nonneg (D.z i + D.z (D.mate i) + 1)]

end Frame

end A57.Triple
end
