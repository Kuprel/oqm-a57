import A57.Search.Prefix

/-!
# A strict saving in the quadratic exponent

Count all surviving prefixes at every length, including the empty
prefix. To count every attempted extension, charge a full column of
signs at each node. All numerical inequalities here are integer ones.
-/

set_option autoImplicit false
noncomputable section
namespace A57.Search
open Finset
open scoped Classical
variable {V : Type*} [Fintype V]

theorem triangle (n : ℕ) : 2*(∑ i ∈ range n, i) + n = n*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    nlinarith

theorem saving {n f t b : ℕ} (hf : f = n/64)
    (ht : t + 15*(∑ i ∈ range n, i) + (∑ i ∈ range f, i) = 15*(n*n+b))
    (hb : 245760*b ≤ n*n) :
    16384*t ≤ 122879*n*n + 123264*n := by
  have h1 : 64*f ≤ n := by omega
  have h2 : n ≤ 64*f+64 := by omega
  have h3 : n*n ≤ 4096*f*f+128*n := by
    linarith [Nat.mul_le_mul_right n h2,Nat.mul_le_mul_left (64*f) h2]
  linarith [triangle n,triangle f]

def limit (n : ℕ) : ℕ := 122879*n*n + 123264*n

namespace Plan
variable (P : Plan V)

def total := ∑ i ∈ range (Fintype.card V), (band (P.m i) P.a).card

def sparse : Prop := 245760*P.total ≤ Fintype.card V*Fintype.card V

theorem charges :
    (∑ i ∈ range (Fintype.card V), P.charge i) +
      15*(∑ i ∈ range (Fintype.card V), i) + (∑ i ∈ range (first V), i) =
        15*(Fintype.card V*Fintype.card V + P.total) := by
  have eq : range (first V) = (range (Fintype.card V)).filter (· < first V) := by
    apply Finset.ext
    intro i
    rw [mem_range,mem_filter,mem_range]
    unfold first
    omega
  have he : (∑ _i ∈ range (Fintype.card V), Fintype.card V) =
      Fintype.card V * Fintype.card V := by simp
  rw [eq,sum_filter,add_assoc,Finset.mul_sum,← sum_add_distrib,← sum_add_distrib,← he,total,
    ← sum_add_distrib,Finset.mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  unfold charge first
  exact Nat.sub_add_cancel (by split <;> omega)

theorem exponent (h : P.sparse) {j : ℕ} (hj : j ≤ Fintype.card V) :
    (∑ i ∈ range j, P.charge i)*16384 ≤ limit (Fintype.card V) := by
  rw [mul_comm]
  apply (Nat.mul_le_mul_left _ (sum_le_sum_of_subset (range_mono hj))).trans
  exact saving rfl P.charges h

set_option exponentiation.threshold 245760 in
theorem width (h : P.Regular) (hs : P.sparse) {j : ℕ} (hj : j ≤ Fintype.card V) :
    (P.prefixes j).card^245760 ≤ 2^limit (Fintype.card V) := by
  rw [show 245760 = 15*16384 by decide,pow_mul]
  apply (Nat.pow_le_pow_left (P.prefix_bound h hj) _).trans
  rw [← pow_mul 2]
  exact Nat.pow_le_pow_right (by decide) (P.exponent hs hj)

/-- Every call that tests an extension, as well as a visit to each leaf.
We overcharge a full batch of signs at the leaves too. -/
def visits : ℕ :=
  ∑ j ∈ range (Fintype.card V + 1), (P.prefixes j).card * 2^Fintype.card V

set_option exponentiation.threshold 245760 in
theorem visits_bound (h : P.Regular) (hs : P.sparse) :
    P.visits^245760 ≤ ((Fintype.card V + 1) * 2^Fintype.card V)^245760 *
      2^limit (Fintype.card V) := by
  obtain ⟨j,hj,hm⟩ := exists_max_image (range (Fintype.card V + 1))
    (fun i => (P.prefixes i).card) ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
  have hh : P.visits ≤ (Fintype.card V + 1) * 2^Fintype.card V * (P.prefixes j).card := by
    have hc := sum_le_card_nsmul (range (Fintype.card V + 1))
      (fun i => (P.prefixes i).card * 2^Fintype.card V)
      ((P.prefixes j).card * 2^Fintype.card V)
      (fun i hi => Nat.mul_le_mul_right _ (hm i hi))
    rwa [smul_eq_mul,card_range,mul_comm (P.prefixes j).card,← mul_assoc] at hc
  apply (Nat.pow_le_pow_left hh _).trans
  rw [mul_pow _ (P.prefixes j).card]
  exact Nat.mul_le_mul_left _ (P.width h hs (Nat.le_of_lt_succ (mem_range.mp hj)))

end Plan
end A57.Search
end
