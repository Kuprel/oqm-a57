import A57.Search.Keys

/-!
# Trial count, including all grid choices and all unsuccessful branches

An unqualified band is charged one trial. At a qualified band we count
every attempt at extending a prefix, including failed attempts, with an
extra full set of attempts at each leaf.
-/

set_option autoImplicit false
noncomputable section
namespace A57.Search
open Finset Matrix
open scoped Classical

theorem sum_power {I : Type*} (s : Finset I) (f : I → ℕ) {q b : ℕ}
    (hq : 0 < q) (h : ∀ i ∈ s, (f i)^q ≤ b) :
    (∑ i ∈ s, f i)^q ≤ s.card^q * b := by
  rcases s.eq_empty_or_nonempty with e|he
  · simp [e,zero_pow hq.ne']
  obtain ⟨i,hi,hm⟩ := exists_max_image s f he
  apply (Nat.pow_le_pow_left (sum_le_card_nsmul s f _ hm) q).trans
  rw [smul_eq_mul,mul_pow]
  exact Nat.mul_le_mul_left _ (h i hi)

variable {V : Type*} [Fintype V] {K : ℕ}

def gridSize (n K : ℕ) := (ticks n K + 1)^(3*n) * (2*n^3*ticks n K + 1)^n

theorem grid_card (V : Type*) [Fintype V] (K : ℕ) :
    Fintype.card (Param V K) = gridSize (Fintype.card V) K := by
  simp only [Param,Digit,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,gridSize]
  rw [show 3*Fintype.card V = Fintype.card V+Fintype.card V+Fintype.card V by omega,
    pow_add,pow_add]
  ring

def localTrials (p : Param V K) (k : ℕ) :=
  if (setup p k).sparse then (setup p k).visits else 1

def trials (V : Type*) [Fintype V] (K : ℕ) :=
  ∑ p : Param V K, ∑ k ∈ range K, localTrials p k

theorem batch_card (p : Param V K) (k : ℕ) :
    (batch p k).card ≤ localTrials p k := by
  unfold batch localTrials
  split
  · apply card_image_le.trans
    let P := setup p k
    apply le_trans (Nat.le_mul_of_pos_right (P.prefixes (Fintype.card V)).card
      (by positivity : 0 < 2^Fintype.card V))
    exact single_le_sum (f := fun j => (P.prefixes j).card * 2^Fintype.card V)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_self _))
  · simp

theorem search_card (V : Type*) [Fintype V] (K : ℕ) :
    (search V K).card ≤ trials V K := by
  unfold trials search
  exact card_biUnion_le.trans (sum_le_sum (fun p _ =>
    card_biUnion_le.trans (sum_le_sum (fun k _ => batch_card p k))))

def overhead (n K : ℕ) := gridSize n K * (K * ((n+1) * 2^n))

set_option exponentiation.threshold 245760 in
theorem trials_bound (hn : 2 ≤ Fintype.card V) (K : ℕ) :
    (trials V K)^245760 ≤
      (overhead (Fintype.card V) K)^245760 * 2^limit (Fintype.card V) := by
  let n := Fintype.card V
  have hh (p : Param V K) (k : ℕ) : (localTrials p k)^245760 ≤
      ((n+1)*2^n)^245760*2^limit n := by
    rw [localTrials]
    split
    · rename_i h
      exact (setup p k).visits_bound (setup_regular hn p k) h
    · rw [one_pow]
      exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hp (p : Param V K) : (∑ k ∈ range K, localTrials p k)^245760 ≤
      K^245760 * (((n+1)*2^n)^245760 * 2^limit n) := by
    simpa only [card_range] using
      sum_power (range K) (localTrials p) (by decide : 0 < 245760) (fun k _ => hh p k)
  have hs := sum_power (univ : Finset (Param V K))
    (fun p => ∑ k ∈ range K, localTrials p k) (by decide : 0 < 245760) (fun p _ => hp p)
  rw [card_univ,grid_card] at hs
  unfold trials overhead
  rw [mul_pow (gridSize _ _),mul_pow K,mul_assoc ((gridSize _ _)^245760),mul_assoc (K^245760)]
  exact hs

end A57.Search
end
