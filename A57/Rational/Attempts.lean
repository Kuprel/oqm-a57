import A57.Rational.List

/-!
# Counting attempts, including repetitions

A rejected parameter-band pair costs one. At an accepted pair charge
one full row of sign trials at every parent and an additional full row
at each leaf. In particular every call to extraction is covered.
-/
set_option autoImplicit false
namespace A57.Compute
open A57.Search SpectralMixing.Layers.Exact Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {K : ℕ}

def attempts (p : Param V K) (k : ℕ) :=
  if 245760 * weight p k ≤ Fintype.card V * Fintype.card V then
    ∑ j ∈ range (Fintype.card V+1), (walk p k j).card * 2^Fintype.card V
  else 1

def totalAttempts (V : Type*) [Fintype V] [DecidableEq V] (K : ℕ) :=
  ∑ p : Param V K, ∑ k ∈ range K, attempts p k

theorem leaves_le (p : Param V K) (k : ℕ) : (leaves p k).card ≤ attempts p k := by
  rw [leaves,attempts]
  split
  · rw [Multiset.card_map]
    apply (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2^Fintype.card V)).trans
    exact single_le_sum (f := fun j => (walk p k j).card * 2^Fintype.card V)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_self _))
  · simp

theorem stream_le (V : Type*) [Fintype V] [DecidableEq V] (K : ℕ) :
    (stream V K).card ≤ totalAttempts V K := by
  rw [stream,Multiset.card_bind,totalAttempts,← sum_eq_multiset_sum]
  refine sum_le_sum fun p _ => ?_
  rw [Function.comp_apply,Multiset.card_bind,← sum_eq_multiset_sum]
  exact sum_le_sum fun k _ => leaves_le p k

theorem records_le (V : Type*) [Fintype V] [DecidableEq V] (K : ℕ) :
    (records V K).card ≤ totalAttempts V K := by
  rw [records]
  split
  · apply (Multiset.card_le_card (Multiset.filter_le _ _)).trans
    rw [Multiset.card_map]
    exact stream_le V K
  · simp

theorem attempts_le (p : Param V K) (k : ℕ) : attempts p k ≤ localTrials p k := by
  classical
  rw [attempts,weight_eq,localTrials,Plan.sparse]
  split
  · unfold Plan.visits
    refine sum_le_sum fun j hj => Nat.mul_le_mul_right _ ?_
    rw [walk_eq,card_val,steps_eq p k (Nat.le_of_lt_succ (mem_range.mp hj))]
    exact card_image_le
  · exact le_rfl

theorem total_le (V : Type*) [Fintype V] [DecidableEq V] (K : ℕ) :
    totalAttempts V K ≤ trials V K := by
  classical
  unfold totalAttempts trials
  apply le_trans (sum_le_sum (s := (univ : Finset (Param V K)))
    (f := fun p => ∑ k ∈ range K, attempts p k)
    (g := fun p => ∑ k ∈ range K, localTrials p k)
    (fun p _ => sum_le_sum (fun k _ => attempts_le p k)))
  exact le_of_eq (sum_congr (by ext; simp) fun _ _ => rfl)

end A57.Compute
