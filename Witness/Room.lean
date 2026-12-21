import Witness.PathLayout

/-!
# Space for addresses and successive divisibility tests
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset JointLift
namespace Many
variable {r u g m n b t : ℕ}

variable {K : Type} [Fintype K] [DecidableEq K]

namespace Grid
variable (G : Grid K)

omit [Fintype K] [DecidableEq K] in
theorem upper (hs : ∀ i, G.h i ≤ 2^b) (s : Finset K) :
    G.volume s ≤ 2^(s.card*b) := by
  rw [Nat.mul_comm,pow_mul]
  exact prod_le_pow_card s G.h _ fun k _ => hs k

omit [Fintype K] [DecidableEq K] in
theorem lower (hs : ∀ i, 2^g ≤ G.h i) (s : Finset K) :
    2^(s.card*g) ≤ G.volume s := by
  rw [Nat.mul_comm,pow_mul,← prod_const]
  exact prod_le_prod' (fun k _ => hs k)

end Grid

namespace Route
variable {G : Grid K} (R : Route G r b)

theorem reserve (h : ∀ i, 2^g ≤ G.h i) (hc : R.root.card+r+2 ≤ Fintype.card K)
    (hb : b+4 ≤ 2*g) : R.Reserve := by
  intro j
  let U := univ \ R.dom j
  have hu : 2 ≤ U.card := by
    unfold U
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
    have := R.length j
    omega
  have hh := G.divides (card_pos.mp (show 0 < U.card by omega))
  refine ⟨G.volume U,dvd_trans (by decide : 2 ∣ 256) hh,?_,?_⟩
  · have he := Nat.mul_le_mul_right g hu
    have hs : R.bits j+3 < U.card*g := by have := R.cap j; omega
    rw [show (8:ℕ) = 2^3 by decide,← pow_add,add_comm]
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) hs).trans_le (G.lower h U)
  · rw [mul_comm]
    exact dvd_of_eq (prod_sdiff (f := G.h) (subset_univ (R.dom j)))

omit [Fintype K] in
theorem tickets {l : ℕ} (h : ∀ i, G.h i ≤ 2^b) (hl : R.root.card+r ≤ l)
    (hb : r+4 ≤ b) (hm : (l+3)*b ≤ m) : Fintype.card R.Tickets < 2^(m - span b) := by
  have hs (j) : R.size j ≤ 2^(l*b) :=
    (G.upper h _).trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ ((R.length j).trans hl)))
  calc
    _ ≤ r*2^(l*b) := R.room hs
    _ < 2^r * 2^(l*b) := Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity)
    _ = 2^(r+l*b) := (pow_add _ _ _).symm
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      rw [add_mul] at hm
      unfold span
      omega

end Route

end Many
end A57.Witness
end
