import Witness.Chunks

/-!
# Sparse disjoint complementary sequences with an explicit bound
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Matrix Finset
namespace Golay
variable {d a n m k : ℕ} [NeZero d]

variable {w g : ℕ}

def price (w g : ℕ) := 4*(g/(w+2)) + tail w + 2

theorem sparse (w g : ℕ) (hm : m < 2^g) (hk : 2^w ≤ k) (h₂ : 2 ≤ k)
    (h : a + 2^k*m ≤ d) : Full d a (2^k*m) (price w g) := by
  induction g using Nat.strong_induction_on generalizing a m k with
  | h g ih =>
    by_cases ht : m < 2^(tail w)
    · obtain ⟨u,rfl⟩ : ∃ u, k = u+2 := ⟨k-2,by omega⟩
      exact (high_bits (tail w) u ht h).weaken (by unfold price; omega)
    have hg : tail w < g := by
      by_contra! he
      exact ht (hm.trans_le (Nat.pow_le_pow_right (by decide) he))
    have hg' := (enough w).trans hg.le
    by_cases he : m%2 = 0
    · have h' : 2^k*m = 2^(k+1)*(m/2) := by
        rw [pow_succ,mul_assoc,show 2*(m/2) = m by omega]
      rw [h'] at h ⊢
      have hn : m/2 < 2^(g-1) := less_bits hm (by omega) (by rw [pow_one]; omega)
      apply (ih (g-1) (by omega) hn (k := k+1) (by omega) (by omega) h).weaken
      have := Nat.div_le_div_right (c := w+2) (show g-1 ≤ g by omega)
      unfold price
      omega
    obtain ⟨i,hi,e,he',r,hr⟩ := summand w (m := m) (by omega) (by omega)
    have h' : 2^k*m = 2^k*(5^i+e) + 2^(k+(w+2))*r := by
      rw [hr,mul_add,pow_add (2:ℕ) k,← mul_assoc]
    rw [h'] at h ⊢
    have hn : r < 2^(g-(w+2)) := less_bits hm hg' (by rw [hr]; exact Nat.le_add_left _ _)
    have p := chunk (d := d) (a := a) (k := k) (hi.trans_le hk) he' (by omega)
    have q := ih (g-(w+2)) (by omega) (a := a+2^k*(5^i+e)) (k := k+(w+2))
      hn (by omega) (by omega) (by omega)
    apply (p.append q).weaken
    have hu : g/(w+2) = (g-(w+2))/(w+2) + 1 := by
      conv_lhs => rw [← Nat.sub_add_cancel hg',Nat.add_div_right _ (by omega)]
    unfold price
    omega

def count (w g : ℕ) := 4*(g/(w+2)) + 4*2^w + 6

theorem thin (w g : ℕ) (hm : m < 2^g) (h : a+m ≤ d) :
    Full d a m (count w g) := by
  let k := 2^w + 1
  have h₂ : 2 ≤ k := by
    have : 0 < (2:ℕ)^w := by positivity
    unfold k
    omega
  have hl := Nat.mod_lt m (show 0 < 2^k by positivity)
  have hh : m/2^k < 2^g := lt_of_le_of_lt (Nat.div_le_self _ _) hm
  have e := Nat.mod_add_div m (2^k)
  have p := shorter (d := d) (a := a) (m := m%2^k) (k-2)
    (by rw [Nat.sub_add_cancel h₂]; exact hl) (by omega)
  have q := sparse (d := d) (a := a+m%2^k) (k := k) w g hh (by unfold k; omega) h₂ (by omega)
  have hc := p.append q
  rw [e] at hc
  exact hc.weaken (by unfold count price tail k; omega)

end Golay
end A57.Witness
end
