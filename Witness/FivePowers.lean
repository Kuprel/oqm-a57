import Witness.Products

/-!
# Lifting a residue of a power of five by one bit
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Matrix Finset
namespace Golay
variable {d a n m k : ℕ} [NeZero d]

theorem lift_five (k : ℕ) :
    ∃ a : ℕ, 5^(2^k) = 1+2^(k+2)*(2*a+1) := by
  induction k with
  | zero => exact ⟨0,rfl⟩
  | succ k ih =>
    obtain ⟨a,ha⟩ := ih
    refine ⟨a+2^k*(2*a+1)^2,?_⟩
    rw [pow_succ (2:ℕ) k,pow_mul,ha,pow_add,pow_add,pow_succ]
    ring

theorem either_bit (x y p : ℕ) (hp : 0 < p) (he : x%p = y%p) :
    x%(p*2) = y%(p*2) ∨ x%(p*2) = (y+p)%(p*2) := by
  have pair (u : ℕ) : u%(p*2) = u%p ∨ u%(p*2) = u%p+p := by
    have e := Nat.mod_mod_of_dvd u (dvd_mul_right p 2)
    have h := Nat.mod_lt u (show 0 < p*2 by omega)
    by_cases lt : u%(p*2) < p
    · exact Or.inl ((Nat.mod_eq_of_lt lt).symm.trans e)
    rw [Nat.mod_eq_sub_mod (le_of_not_gt lt),Nat.mod_eq_of_lt (by omega)] at e
    omega
  have aux : (y+p)%(p*2) = (y%(p*2) + p)%(p*2) := by
    rw [Nat.add_mod y p (p*2),Nat.mod_eq_of_lt (show p < p*2 by omega)]
  rcases pair x with hx|hx <;> rcases pair y with hy|hy
  · left; omega
  · right
    rw [aux,hy,show y%p+p+p = y%p + p*2 by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (show y%p < p*2 by have := Nat.mod_lt y hp; omega)]
    omega
  · right
    rw [aux,hy,Nat.mod_eq_of_lt (show y%p+p < p*2 by have := Nat.mod_lt y hp; omega)]
    omega
  · left; omega

theorem toggle_five (i k : ℕ) :
    5^(i+2^k) % (2^(k+2)*2) = (5^i + 2^(k+2)) % (2^(k+2)*2) := by
  obtain ⟨a,ha⟩ := lift_five k
  obtain ⟨b,hb⟩ : Odd ((5:ℕ)^i) := Odd.pow (by decide : Odd (5:ℕ))
  have e : 5^(i+2^k) = (5^i + 2^(k+2)) + 2^(k+2)*2*(2*a*b+a+b) := by
    rw [pow_add,ha,hb]
    ring
  rw [e,Nat.add_mul_mod_self_left]

theorem cover_five (k : ℕ) (hm : m%4 = 1) :
    ∃ i < 2^k, m%2^(k+2) = 5^i%2^(k+2) := by
  induction k with
  | zero => exact ⟨0,by decide,hm⟩
  | succ k ih =>
    obtain ⟨i,hi,he⟩ := ih
    have h := either_bit m (5^i) (2^(k+2)) (by positivity) he
    rw [show k+1+2 = k+2+1 by omega,pow_succ (2:ℕ) (k+2),pow_succ]
    rcases h with h|h
    · exact ⟨i,by omega,h⟩
    · exact ⟨i+2^k,by omega,h.trans (toggle_five i k).symm⟩

end Golay
end A57.Witness
end
