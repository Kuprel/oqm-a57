import A57.Rational.Attempts

/-!
# A finite work model for the whole listing

Each chart pays for its initial checks. On a passing chart charge every
Cramer system, comparison of two ball elements, orientation, extension
by a piece, coverage check, and Gram determinant up to and including
all single-vector extensions. Checks skipped by short circuiting are
also charged. Trials measure local computations.
-/
set_option autoImplicit false
namespace A57.Compute
open A57.Search Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {K : ℕ}

def candidates (n : ℕ) := (2*n+1)^n
def charts (n : ℕ) := (n*n)^n
def perSum (n : ℕ) := 1 + n*2^n*(1+2*n)

def perChart (n : ℕ) :=
  let b := candidates n
  1 + b + b*b + b + n*(b*b) + b*perSum n

def chartTrials (Z : Matrix V V ℚ) (p : Slots V) :=
  if Ready Z p then
    let n := Fintype.card V
    let B := ball Z p
    let P := pieces B
    1 + candidates n + B.card*B.card + B.card +
      (∑ j ∈ range n, P.card*(grow P j).card) + (grow P n).card*perSum n
  else 1

def keyTrials (Z : Matrix V V ℚ) := ∑ p : Slots V, chartTrials Z p

def work (V : Type*) [Fintype V] [DecidableEq V] (K : ℕ) :=
  totalAttempts V K + ((stream V K).map keyTrials).sum

def factor (n K : ℕ) := overhead n K * (1 + charts n*perChart n)

omit [DecidableEq V] in
theorem choices (V : Type*) [Fintype V] :
    Fintype.card (Slots V) = charts (Fintype.card V) ∧
    Fintype.card (Input V) = candidates (Fintype.card V) ∧
    Fintype.card (Finset (Index V)) = 2^Fintype.card V := by
  simp [Slots,Input,Index,charts,candidates]

theorem trials_chart_le [Nonempty V] (Z : Matrix V V ℚ) (p : Slots V) :
    chartTrials Z p ≤ perChart (Fintype.card V) := by
  rw [chartTrials]
  split
  · rename_i h
    obtain ⟨a⟩ := chart_key h.1
    let n := Fintype.card V
    let B := ball Z p
    let P := pieces B
    let b := candidates n
    have hb : B.card ≤ b := ball_bound Z p
    have hp : P.card ≤ b :=
      (card_filter_le _ _).trans ((card_filter_le _ _).trans hb)
    have hg (j : ℕ) : (grow P j).card ≤ b := (card_le_card (grow_subset a h.1 j)).trans hb
    have ht : (∑ j ∈ range n, P.card*(grow P j).card) ≤ n*(b*b) := by
      simpa only [smul_eq_mul,card_range] using sum_le_card_nsmul (range n)
        (fun j => P.card*(grow P j).card) (b*b) (fun j _ => Nat.mul_le_mul hp (hg j))
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add le_rfl (Nat.mul_le_mul hb hb)) hb) ht) (Nat.mul_le_mul_right _ (hg n))
  · unfold perChart
    dsimp
    omega

theorem trials_key_le [Nonempty V] (Z : Matrix V V ℚ) :
    keyTrials Z ≤ charts (Fintype.card V) * perChart (Fintype.card V) := by
  simpa only [keyTrials,smul_eq_mul,card_univ,(choices V).1] using
    sum_le_card_nsmul univ (chartTrials Z) (perChart (Fintype.card V))
      (fun p _ => trials_chart_le Z p)

theorem card_extracted [Nonempty V] (Z : Matrix V V ℚ) (p : Slots V) :
    (part Z p).card ≤ chartTrials Z p := by
  have h := part_bound Z p
  rw [chartTrials]
  split
  · apply h.trans
    change candidates (Fintype.card V) ≤ _
    dsimp
    omega
  · simp [part, *]

theorem card_family [Nonempty V] (Z : Matrix V V ℚ) : (family Z).card ≤ keyTrials Z :=
  card_biUnion_le.trans (sum_le_sum fun p _ => card_extracted Z p)

theorem key_total_le [Nonempty V] (K : ℕ) :
    ((stream V K).map keyTrials).sum ≤
      totalAttempts V K * (charts (Fintype.card V)*perChart (Fintype.card V)) := by
  apply le_trans _ (Nat.mul_le_mul_right _ (stream_le V K))
  have h := Multiset.sum_le_card_nsmul ((stream V K).map keyTrials)
    (charts (Fintype.card V)*perChart (Fintype.card V)) (by
      intro x hx
      obtain ⟨Z,_,rfl⟩ := Multiset.mem_map.mp hx
      exact trials_key_le Z)
  simpa only [smul_eq_mul,Multiset.card_map] using h

theorem work_le [Nonempty V] (K : ℕ) :
    work V K ≤ trials V K * (1 + charts (Fintype.card V)*perChart (Fintype.card V)) := by
  apply le_trans _ (Nat.mul_le_mul_right _ (total_le V K))
  rw [work,Nat.mul_add,Nat.mul_one]
  exact Nat.add_le_add_left (key_total_le K) _

set_option exponentiation.threshold 245760 in
theorem work_bound (hn : 2 ≤ Fintype.card V) (K : ℕ) :
    (work V K)^245760 ≤
      (factor (Fintype.card V) K)^245760 * 2^limit (Fintype.card V) := by
  let _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  apply (Nat.pow_le_pow_left (work_le K) _).trans
  rw [mul_pow,factor,mul_pow (overhead _ _),mul_right_comm (overhead _ _ ^ 245760)]
  exact Nat.mul_le_mul_right _ (trials_bound hn K)

theorem list_length (V : Type*) [Fintype V] [DecidableEq V] (K : ℕ) :
    (listAll V K).card ≤ work V K := by
  rw [listAll,records]
  split
  · rename_i hn
    let _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    rw [Multiset.bind_filter,Multiset.bind_map,Multiset.card_bind,work]
    apply le_trans _ (Nat.le_add_left _ _)
    refine Multiset.sum_map_le_sum_map _ _ fun Z _ => ?_
    rw [Function.comp_apply]
    dsimp only
    split
    · rw [card_val]
      exact card_family Z
    · simp
  · simp

end A57.Compute
