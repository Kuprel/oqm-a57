import Witness.FivePowers
import Witness.Compact

/-!
# Removing a bounded odd summand with prescribed low bits
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Matrix Finset
namespace Golay
variable {d a n m k : ℕ} [NeZero d]

variable {w g : ℕ}

def tail (w : ℕ) := 3 * 2^w

theorem enough (w : ℕ) : w+2 ≤ tail w := by
  have : w < 2^w := Nat.lt_pow_self (by decide)
  unfold tail
  omega

theorem summand (w : ℕ) (hm : m%2 = 1) (hl : 2^(tail w) ≤ m) :
    ∃ i < 2^w, ∃ e, (e = 0 ∨ e = 2) ∧ ∃ r, m = 5^i + e + 2^(w+2)*r := by
  obtain ⟨u,e,he,hu,h⟩ : ∃ u e, (e = 0 ∨ e = 2) ∧ u%4 = 1 ∧ u+e = m := by
    by_cases h : m%4 = 1
    · exact ⟨m,0,Or.inl rfl,h,rfl⟩
    · exact ⟨m-2,2,Or.inr rfl,by omega,by omega⟩
  obtain ⟨i,hi,hf⟩ := cover_five w hu
  refine ⟨i,hi,e,he,?_⟩
  have eq : 5^i + e ≡ m [MOD 2^(w+2)] := by
    rw [← h]
    exact Nat.ModEq.add_right e hf.symm
  have hb : 5^i + e ≤ m := by
    calc
      _ ≤ 8^i*8 := by
        have hh : 5^i ≤ (8:ℕ)^i := Nat.pow_le_pow_left (by decide) _
        have ht : 0 < (8:ℕ)^i := by positivity
        omega
      _ = 2^(3*(i+1)) := by rw [pow_mul,pow_succ]; rfl
      _ ≤ 2^(tail w) := Nat.pow_le_pow_right (by decide) (by unfold tail; omega)
      _ ≤ _ := hl
  obtain ⟨r,hr⟩ := (Nat.modEq_iff_dvd' hb).mp eq
  exact ⟨r,by omega⟩

theorem chunk {i e : ℕ} (hi : i < k) (he : e = 0 ∨ e = 2)
    (h : a + 2^k*(5^i+e) ≤ d) : Full d a (2^k*(5^i+e)) 4 := by
  rcases he with rfl|rfl
  · exact (factor i k hi h).weaken (by decide)
  rw [mul_add] at h ⊢
  have p := factor (d := d) (a := a) i k hi (by omega)
  have q := pair (d := d) (a := a+2^k*5^i) k (by rw [pow_succ]; omega)
  rw [pow_succ] at q
  exact p.append q

theorem less_bits {r : ℕ} (hm : m < 2^g) (hg : w ≤ g) (hr : 2^w*r ≤ m) :
    r < 2^(g-w) := by
  have hi := hr.trans_lt hm
  have he : 2^g = 2^w * 2^(g-w) := by rw [← pow_add,Nat.add_sub_of_le hg]
  rw [he] at hi
  exact (Nat.mul_lt_mul_left (by positivity)).mp hi

end Golay
end A57.Witness
end
