import A57.AllBases

/-!
# A nonzero coefficient and a support that cancels

All pairs have both orders. On either axis the cycle atom contributes
-4096 on its own. The support consisting of both atoms contributes
4096, even though its full sum is excluded.
-/
set_option autoImplicit false
noncomputable section
namespace A57.FourFrame
open Finset A57.Order
open scoped Classical

variable {a b : ℝ} (ha : a^2 + b^2 = 1/2)

include ha in
theorem visible_at_axis (h : a*b = 0) (i j : I) :
    (i ≠ j ∧ ∃ u, Q a b u i * Q a b u j ≠ 0) ↔
      i ≠ j ∧ (i.val < 2 ∨ j.val < 2) := by
  have e : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! he
    rw [he.1,he.2] at ha
    norm_num at ha
  have e' : b ≠ 0 ∨ a ≠ 0 := e.symm
  have h0 := mul_eq_zero.mp h
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.exists_fin_succ,I,Q,Fin.ext_iff,h,show b*a=0 by rw [mul_comm,h]] <;>
    tauto

set_option maxHeartbeats 700000 in
set_option maxRecDepth 4096 in
include ha in
theorem evaluate_cycle (h : a*b = 0) :
    Reduction.evaluate (difference (Q a b)) {z 0 1} = -4096 := by
  simp only [Reduction.evaluate,Finset.sum_singleton,difference]
  rw [Finset.prod_coe_sort (visible (Q a b)) (fun p => z 0 1 p.1 - z 0 1 p.2),
    visible,Finset.prod_filter,Fintype.prod_prod_type]
  simp only [visible_at_axis ha h]
  simp only [I,Fin.prod_univ_four]
  have h2 : z 0 1 2 = 0 := by change -(0:ℝ) = 0; simp
  have h3 : z 0 1 3 = 0 := by change -(0:ℝ) = 0; simp
  simp only [h2,h3]
  norm_num [z,Fin.ext_iff]

include ha in
theorem evaluates (s : Finset (I → ℝ)) {x y : ℝ} (hx : bit x) (hy : bit y)
    (he : ∑ v ∈ s, v = z x y) :
    Reduction.evaluate (difference (Q a b)) s ≠ 0 ↔ a*b = 0 ∧ x = 0 ∧ y = 1 := by
  rw [separates,he,collision_bits ha hx hy]

theorem single_eval {J S : Type*} [Fintype J] [DecidableEq J] [DecidableEq S]
    (w : J → S → ℝ) (h0 : Reduction.coefficient w ∅ = 0) (v : S) :
    Reduction.evaluate w {v} = Reduction.coefficient w {v} := by
  rw [Reduction.expansion]
  refine sum_eq_single_of_mem (s := ({v}: Finset S).powerset) (f := Reduction.coefficient w) {v} (mem_powerset.mpr (Subset.refl _)) ?_
  intro t ht hn
  rcases eq_empty_or_nonempty t with h|⟨x,hx⟩
  · rwa [h]
  have hs := mem_powerset.mp ht
  obtain rfl := mem_singleton.mp (hs hx)
  exact (hn (Subset.antisymm hs (singleton_subset_iff.mpr hx))).elim

include ha in
theorem coefficient_cycle :
    Reduction.coefficient (difference (Q a b)) {z 0 1} = if a*b = 0 then -4096 else 0 := by
  let w := difference (Q a b)
  have he : Reduction.evaluate w ∅ = 0 := by
    apply not_ne_iff.mp
    rw [evaluates ha _ (Or.inl rfl) (Or.inl rfl) (by simp [zero_coords])]
    simp
  have h0 : Reduction.coefficient w ∅ = 0 := by
    rw [Reduction.expansion] at he
    simpa using he
  have h1 := single_eval w h0 (z 0 1)
  change Reduction.coefficient w _ = _
  rw [← h1]
  split
  · exact evaluate_cycle ha (by assumption)
  · apply not_ne_iff.mp
    rw [evaluates ha _ (Or.inl rfl) (Or.inr rfl) (by simp)]
    simp [*]


theorem two_eval {J S : Type*} [Fintype J] [DecidableEq J] [DecidableEq S]
    (w : J → S → ℝ) (h0 : Reduction.coefficient w ∅ = 0) (x y : S) (hn : x ≠ y) :
    Reduction.evaluate w {x,y} =
      Reduction.coefficient w {x,y} + Reduction.evaluate w {x} + Reduction.evaluate w {y} := by
  have e : ({x,y} : Finset S).powerset = {{x,y},{x},{y},∅} := by
    erw [powerset_insert {y} x,powerset_insert ∅ y]
    simp
    ext s
    simp only [mem_insert,mem_singleton]
    tauto
  rw [Reduction.expansion,e,single_eval w h0 x,single_eval w h0 y]
  have hxy : ({x,y} : Finset S) ≠ {x} := by
    intro he
    have hy : y ∈ ({x}:Finset S) := he ▸ (show y ∈ ({x,y}:Finset S) from by simp)
    exact hn (mem_singleton.mp hy).symm
  simp [h0,hxy,hn,add_assoc]

include ha in
theorem coefficient_both :
    Reduction.coefficient (difference (Q a b)) {z 1 0,z 0 1} =
      if a*b = 0 then 4096 else 0 := by
  let w := difference (Q a b)
  have he : Reduction.evaluate w ∅ = 0 := by
    apply not_ne_iff.mp
    rw [evaluates ha _ (Or.inl rfl) (Or.inl rfl) (by simp [zero_coords])]
    simp
  have h0 : Reduction.coefficient w ∅ = 0 := by
    rw [Reduction.expansion] at he
    simpa using he
  have hn : z 1 0 ≠ z 0 1 := by simp [coords]
  have h10 : Reduction.evaluate w {z 1 0} = 0 := by
    apply not_ne_iff.mp
    rw [evaluates ha _ (Or.inr rfl) (Or.inl rfl) (by simp)]
    simp
  have h11 : Reduction.evaluate w {z 1 0,z 0 1} = 0 := by
    apply not_ne_iff.mp
    rw [evaluates ha _ (Or.inr rfl) (Or.inr rfl) (by simp [hn,add_coords])]
    simp
  rw [two_eval w h0 _ _ hn,h10,single_eval w h0,coefficient_cycle ha] at h11
  change Reduction.coefficient w _ = _
  by_cases ha0 : a*b = 0 <;> simp only [ha0, if_true, if_false] at h11 ⊢ <;> linarith

end A57.FourFrame
end
