import A57.Search.Scales

/-!
# The finite grid and a sparse scale

For fixed mesh data, the total number of exceptional entries summed
over all scales is at most n squared. Thus at least one scale qualifies
for the prefix count.
-/

set_option autoImplicit false
noncomputable section
namespace A57.Search
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] {K n : ℕ}

abbrev Param (V : Type*) [Fintype V] (K : ℕ) :=
  let n := Fintype.card V
  let D := ticks n K
  (Fin n → Digit D) × (Fin n → Digit D) × (V → Digit D) × (Fin n → Fin (2*n^3*D+1))

def trim (n k : ℕ) (x : ℝ) := if x < scale n (k+1) then 0 else x

def raw (p : Param V K) (i : ℕ) (v : V) : ℝ :=
  if hi : i < Fintype.card V then mag (p.1 ⟨i,hi⟩) (p.2.1 ⟨i,hi⟩) (p.2.2.1 v) else 0

def setup (p : Param V K) (k : ℕ) : Plan V where
  m i v := trim (Fintype.card V) k (raw p i v)
  a := scale (Fintype.card V) k
  ε := tolerance (Fintype.card V) k

def energy (p : Param V K) (i : Fin (Fintype.card V)) : ℝ :=
  ((p.2.2.2 i).val:ℝ) / ticks (Fintype.card V) K - (Fintype.card V:ℝ)^3

theorem setup_regular (h : 2 ≤ Fintype.card V) (p : Param V K) (k : ℕ) :
    (setup p k).Regular := by
  refine ⟨by omega,scale_pos h k,scale_unit h k,?_,tolerance_small h k⟩
  exact mul_nonneg (by positivity) (scale_pos h _).le

theorem trim_band {k : ℕ} {x : ℝ}
    (h : trim n k x ≠ 0 ∧ trim n k x < scale n k) :
    scale n (k+1) ≤ x ∧ x < scale n k := by
  unfold trim at h
  split at h
  · exact (h.1 rfl).elim
  · exact ⟨le_of_not_gt (by assumption),h.2⟩

theorem one_band (hn : 2 ≤ Fintype.card V) (p : Param V K) (i : ℕ) (v : V) :
    (∑ k ∈ range K, if v ∈ band ((setup p k).m i) (setup p k).a then 1 else 0) ≤ 1 := by
  rw [← card_filter]
  apply card_le_one.mpr
  intro j hj l hl
  have h1 := trim_band (n := Fintype.card V) (k := j) (x := raw p i v)
    (mem_filter.mp (mem_filter.mp hj).2).2
  have h2 := trim_band (n := Fintype.card V) (k := l) (x := raw p i v)
    (mem_filter.mp (mem_filter.mp hl).2).2
  rcases lt_trichotomy j l with e|e|e
  · exact (h2.2.not_ge ((scale_mono hn (show j+1 ≤ l by omega)).trans h1.1)).elim
  · exact e
  · exact (h1.2.not_ge ((scale_mono hn (show l+1 ≤ j by omega)).trans h2.1)).elim

theorem total_bands (hn : 2 ≤ Fintype.card V) (p : Param V K) :
    ∑ k ∈ range K, (setup p k).total ≤ Fintype.card V * Fintype.card V := by
  unfold Plan.total
  rw [sum_comm]
  apply le_trans (sum_le_card_nsmul _ _ (Fintype.card V) ?_)
  · rw [card_range,smul_eq_mul]
  · intro i _
    simp only [band,card_filter]
    rw [sum_comm]
    have he := sum_le_card_nsmul univ
      (fun v => ∑ k ∈ range K, if v ∈ band ((setup p k).m i) (setup p k).a
          then (1:ℕ) else 0) 1 (fun v _ => one_band hn p i v)
    simpa only [band,mem_filter,mem_univ,true_and,card_univ,smul_eq_mul,mul_one] using he

theorem some_band (hn : 2 ≤ Fintype.card V) (hK : 245760 ≤ K) (p : Param V K) :
    ∃ k ∈ range K, (setup p k).sparse := by
  have hh : (∑ k ∈ range K, 245760*(setup p k).total) ≤
      ∑ _k ∈ range K, Fintype.card V*Fintype.card V := by
    rw [← Finset.mul_sum,sum_const,card_range,smul_eq_mul]
    exact Nat.mul_le_mul hK (total_bands hn p)
  exact exists_le_of_sum_le ⟨0,mem_range.mpr (by omega)⟩ hh

theorem trim_estimate (hn : 2 ≤ n) (k : ℕ) {x : ℝ} (he : 0 ≤ x ∧ x ≤ 1) :
    0 ≤ trim n k x ∧ trim n k x ≤ 1 ∧ |trim n k x - x| ≤ scale n (k+1) := by
  unfold trim
  split
  · next e =>
    rw [zero_sub,abs_neg,abs_of_nonneg he.1]
    exact ⟨le_rfl,zero_le_one,e.le⟩
  · exact ⟨he.1,he.2,by simpa using (scale_pos hn (k+1)).le⟩

end A57.Search
end
