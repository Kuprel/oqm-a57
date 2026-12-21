import Witness.Sublinear
import Mathlib.Data.Nat.Choose.Factorization

/-!
# An elementary supply of independent odd factors
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset JointLift
namespace Many
variable {r u g m n b t : ℕ}

def primes (n : ℕ) := (range (n+1)).filter Nat.Prime

/-- One factor no larger than the order for every prime. -/
theorem central_bound (hn : 0 < n) :
    Nat.centralBinom n ≤ (2*n)^(primes (2*n)).card := by
  let f := fun p => p ^ (Nat.centralBinom n).factorization p
  have hp : ∏ p ∈ primes (2*n), f p = Nat.centralBinom n := by
    unfold primes
    refine (prod_filter_of_ne ?_).trans (Nat.prod_pow_factorization_centralBinom n)
    intro p _ he
    by_contra h
    simp [f,Nat.factorization_eq_zero_of_not_prime _ h] at he
  rw [← hp,← prod_const]
  apply prod_le_prod' (fun p _ => ?_)
  exact Nat.pow_factorization_choose_le (show 0 < 2*n by omega)

/-- A binary length estimate from the central binomial coefficient. -/
theorem plentiful (hg : 3 ≤ g) :
    2^g < g + g*(primes (2^g)).card := by
  obtain ⟨a,rfl⟩ : ∃ a, g = a+1 := ⟨g-1,by omega⟩
  have hn : 4 ≤ 2^a := Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) (show 2 ≤ a by omega)
  have h := Nat.four_pow_lt_mul_centralBinom (2^a) hn
  have hb := central_bound (n := 2^a) (by positivity)
  have ht : 2^(2^(a+1)) < 2^((a+1)+(a+1)*(primes (2^(a+1))).card) := by
    calc
      _ = 4^(2^a) := by rw [pow_succ' (2:ℕ) a,pow_mul]; rfl
      _ < _ := h
      _ ≤ 2^(a+1)*(2*2^a)^(primes (2*2^a)).card :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) hb
      _ = _ := by rw [pow_add (2:ℕ) (a+1),pow_mul,pow_succ' (2:ℕ) a]
  by_contra! h'
  exact ht.not_ge (Nat.pow_le_pow_right (by decide) h')

theorem square_bound (hu : 4 ≤ u) : u*u ≤ 2^u := by
  induction u, hu using Nat.le_induction with
  | base => decide
  | succ u hu ih => rw [pow_succ]; nlinarith

theorem plenty {k : ℕ} (hg : 3 ≤ g) (hu : 4 ≤ u) (hle : u ≤ g)
    (big : 2*g*(k+1) ≤ u*u) : k*2^(g-u) ≤ ((primes (2^g)).erase 2).card := by
  have h := plentiful hg
  have hf : (primes (2^g)).card ≤ ((primes (2^g)).erase 2).card + 1 := by
    rw [card_erase_of_mem (show 2 ∈ primes (2^g) from mem_filter.mpr ⟨mem_range.mpr
      (by have := Nat.lt_two_pow_self (n := g); omega),Nat.prime_two⟩)]
    omega
  let z := 2^(g-u)
  have hz : 1 ≤ z := Nat.one_le_pow _ _ (by decide)
  have hl : 2*g*(k+1)*z ≤ 2^g := by
    have hd := Nat.mul_le_mul_right z (big.trans (square_bound hu))
    unfold z at hd ⊢
    rwa [← pow_add,Nat.add_sub_of_le hle] at hd
  by_contra! hb
  have hm : (primes (2^g)).card ≤ k*z := by unfold z; omega
  have hx := Nat.mul_le_mul_left g hm
  nlinarith [Nat.mul_le_mul_left g hz]

end Many
end A57.Witness
end
