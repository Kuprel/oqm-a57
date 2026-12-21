import A57.Gap.Discounts
import A57.Gap.Split

/-!
# A covering inequality for finite positive discounts

It is enough to account for each positive term by a different entry of
the list. The list itself may overcount, including duplicate entries.
-/
set_option autoImplicit false
namespace A57.Gap
open Finset

open scoped Classical

variable {V K : Type*} [DecidableEq K]

theorem list_bound (l : List K) (w : K → ℕ) : l.toFinset.sum w ≤ (l.map w).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.toFinset_cons,List.map_cons,List.sum_cons]
    by_cases h : x ∈ l.toFinset
    · rw [insert_eq_of_mem h]
      omega
    · rw [sum_insert h]
      exact Nat.add_le_add_left ih _

theorem cover [Nonempty K] (s : Finset V) (g : V → ℝ) (l : List K) (w : K → ℕ)
    (R : V → K → Prop)
    (ha : ∀ i ∈ s, 0 < g i → ∃ t ∈ l, R i t ∧ g i ≤ w t)
    (hu : ∀ i ∈ s, ∀ j ∈ s, ∀ t, R i t → R j t → i = j) :
    (∑ i ∈ s, g i) ≤ ((l.map w).sum:ℝ) := by
  let a := s.filter fun i => 0 < g i
  have h : ∀ i ∈ a, ∃ t ∈ l, R i t ∧ g i ≤ w t :=
    fun i hi => ha i (mem_filter.mp hi).1 (mem_filter.mp hi).2
  choose! t ht using h
  have hs (i : V) (hi : i ∈ a) := (mem_filter.mp hi).1
  have hinj : Set.InjOn t (a : Set V) := by
    intro i hi j hj e
    exact hu i (hs i hi) j (hs j hj) (t j) (e ▸ (ht i hi).2.1) (ht j hj).2.1
  have hsub : a.image t ⊆ l.toFinset := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact List.mem_toFinset.mpr (ht i hi).1
  calc
    _ ≤ ∑ i ∈ a, g i := by
      rw [← sum_filter_add_sum_filter_not s (fun i => 0 < g i)]
      exact add_le_of_nonpos_right (sum_nonpos fun i hi => le_of_not_gt (mem_filter.mp hi).2)
    _ ≤ ∑ i ∈ a, (w (t i):ℝ) := sum_le_sum fun i hi => (ht i hi).2.2
    _ = (↑((a.image t).sum w) : ℝ) := by rw [sum_image hinj,Nat.cast_sum]
    _ ≤ _ := by exact_mod_cast (sum_le_sum_of_subset hsub (f := w)).trans (list_bound l w)

theorem cheapest {d : ℕ} {a : Record} (h : a ∈ candidates d) :
    ∃ r ∈ costs d, r.tag = a.tag ∧ r.price ≤ a.price := by
  rw [costs]
  split
  · let s := (candidates d).toFinset.filter (fun r => r.tag = a.tag)
    have ha : a ∈ s := mem_filter.mpr ⟨List.mem_toFinset.mpr h,rfl⟩
    obtain ⟨r,hr,hle⟩ := exists_min_image s Record.price ⟨a,ha⟩
    obtain ⟨he,ht⟩ := mem_filter.mp hr
    refine ⟨r,List.mem_filter.mpr ⟨List.mem_eraseDups.mpr (List.mem_toFinset.mp he),?_⟩,
      ht,hle a ha⟩
    simp only [Bool.not_eq_true',List.any_eq_false,List.mem_eraseDups,Bool.and_eq_true,
      beq_iff_eq,decide_eq_true_eq]
    intro b hb hh
    exact (hle b (mem_filter.mpr ⟨List.mem_toFinset.mpr hb,hh.1.trans ht⟩)).not_gt hh.2
  · exact ⟨a,h,rfl,le_rfl⟩

end A57.Gap
