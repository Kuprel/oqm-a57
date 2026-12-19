import A57.Rational.Growth

/-!
# Comparison with testing one representative per connected class

Even after allowing any fixed factor n^(d*n) and charging n! for
permutations, the work is eventually strictly below the number of free
choices of edges away from a prescribed universal vertex.
-/
set_option autoImplicit false
namespace A57.Compute

theorem square_exp (k : ℕ) (h : 4 ≤ k) : k*k ≤ 2^k := by
  induction k, h using Nat.le_induction with
  | base => decide
  | succ k h ih =>
    rw [pow_succ]
    nlinarith

theorem log_small (c n : ℕ) (h : 2^(c+4) ≤ n) :
    c*(Nat.log 2 n + 1) < n := by
  have h1 := Nat.le_log_of_pow_le (by decide : 1 < 2) h
  have h2 : 0 < n := lt_of_lt_of_le (by positivity) h
  apply lt_of_lt_of_le _ (Nat.pow_log_le_self 2 h2.ne')
  apply lt_of_lt_of_le _ (square_exp _ (by omega))
  nlinarith [Nat.mul_le_mul_right (Nat.log 2 n + 1) h1]

theorem edge_room (c n : ℕ) (hn : 2 ≤ n) (h : (c+368640)*(Nat.log 2 n + 1) < n) :
    (Nat.log 2 n + 1)*(c*n) + 122879*n*n < 245760 * ((n-1).choose 2) := by
  have hm : n*n ≤ 2*((n-1).choose 2) + 3*n := by
    rw [Nat.choose_two_right]
    have h0 : (n-1)*(n-1-1)+3*n = n*n+2 := by
      have ha : n-1+1 = n := by omega
      have hb : n-1-1+2 = n := by omega
      nlinarith
    omega
  have ht := Nat.mul_lt_mul_of_pos_right h (show 0 < n by omega)
  linarith [Nat.zero_le (Nat.log 2 n*n)]

set_option exponentiation.threshold 245760 in
theorem fixed_extra (K d : ℕ) : ∃ c : ℕ, ∀ n ≥ 2,
    (work (Fin n) K * n^(d*n) * n.factorial)^245760 ≤ n^(c*n) * 2^(122879*n*n) := by
  obtain ⟨c,hc⟩ := leading K
  obtain ⟨e,he⟩ := ((((Bound.order 0).grow d).mul Bound.factorial).power 245760)
  refine ⟨c+e,fun n hn => ?_⟩
  have ht := he n hn
  rw [pow_one] at ht
  rw [mul_assoc,mul_pow (work _ _),add_mul,pow_add,mul_right_comm (n^(c*n))]
  exact Nat.mul_le_mul (hc n hn) ht

set_option exponentiation.threshold 245760 in
theorem beats (K d : ℕ) : ∃ N, ∀ n ≥ N,
    work (Fin n) K * n^(d*n) * n.factorial < 2^((n-1).choose 2) := by
  obtain ⟨c,hc⟩ := fixed_extra K d
  refine ⟨2 + 2^(c+368640+4),fun n hn => ?_⟩
  have h2 : 2 ≤ n := le_trans (Nat.le_add_right _ _) hn
  have h3 := log_small (c+368640) n ((Nat.le_add_left _ _).trans hn)
  apply (Nat.pow_lt_pow_iff_left (by decide : 245760 ≠ 0)).mp
  apply lt_of_le_of_lt (hc n h2)
  have hlog : n ≤ 2^(Nat.log 2 n + 1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hlog (c*n)))
  rw [← pow_mul,← pow_add,← pow_mul,mul_comm ((n-1).choose 2)]
  exact Nat.pow_lt_pow_right (by decide) (edge_room c n h2 h3)

end A57.Compute
