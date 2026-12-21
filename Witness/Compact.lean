import Witness.Grouping

/-!
# At most g+2 complementary sequences for d ≤ 2^g

The last two bits cost at most three sequences. Group the remaining
bits into fours. The leading group may have fewer than four bits.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness.Golay
variable {a d m : ℕ} [NeZero d]

theorem high_bits (l k : ℕ) (hm : m < 2^l) (h : a+2^(k+2)*m ≤ d) :
    Full d a (2^(k+2)*m) (l+2) := by
  induction l using Nat.strong_induction_on generalizing m a k with
  | h l ih =>
    by_cases hs : l < 4
    · by_cases hl : l < 2
      · have : m < 2^1 := lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega))
        have : m = 0 ∨ m = 1 := by omega
        apply (piece k m _ h).weaken (by omega)
        rcases this with rfl|rfl <;> decide
      · have : m < 2^4 := lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega))
        exact (compact k m this h).weaken (by omega)
    obtain ⟨b,rfl⟩ : ∃ b, l = b+4 := ⟨l-4,by omega⟩
    rw [pow_add] at hm
    have he : 2^(k+2)*m = 2^(k+2)*(m%16) + 2^(k+4+2)*(m/16) := by
      conv_lhs => rw [← Nat.mod_add_div m 16]
      rw [show k+4+2=k+2+4 by omega,pow_add (2:ℕ) (k+2) 4]
      ring
    rw [he] at h ⊢
    have p := compact (d := d) (a := a) k (m%16) (by omega) (by omega)
    have q := @ih b (by omega) (a+2^(k+2)*(m%16)) (m/16)
      (k+4) (by omega) (by omega)
    exact (p.append q).weaken (by omega)

theorem shorter (l : ℕ) (hm : m < 2^(l+2)) (h : a+m ≤ d) :
    Full d a m (l+5) := by
  rw [pow_add] at hm
  have p := fill (a := a) (m := m%4) (d := d) 1 (by omega) (by omega)
  have q := high_bits (a := a+m%4) (m := m/4) (d := d) l 0 (by omega) (by omega)
  have eq : m%4+2^(0+2)*(m/4) = m := by omega
  have r := p.append q
  rw [eq] at r
  exact r.weaken (by omega)

theorem best (g : ℕ) (hm : m < 2^(g+1)) (h : a+m ≤ d) :
    Full d a m (min (2*g+1) (g+4)) := by
  by_cases hs : 2*g+1 ≤ g+4
  · rw [min_eq_left hs]
    exact fill g hm h
  rw [min_eq_right (by omega)]
  cases g with
  | zero => omega
  | succ g => exact shorter g hm h

end A57.Witness.Golay
end
