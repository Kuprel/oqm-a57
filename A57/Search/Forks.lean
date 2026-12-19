import A57.Statement

/-!
# Counting common neighbours

For a finite bipartite relation, count ordered pairs (allowing equal
members) with a common neighbour in each part. Their arithmetic mean
bounds the number of edges. The same inequality will be used twice.
-/

set_option autoImplicit false
noncomputable section
namespace A57.Search
open Finset
open scoped Classical
variable {E X Y : Type*} [Fintype E] [Fintype X] [Fintype Y]

def forks (x : E → X) (y : E → Y) : Finset (X × X) :=
  univ.filter fun p => ∃ a b, x a = p.1 ∧ x b = p.2 ∧ y a = y b

omit [Fintype Y] in
theorem mem_forks {x : E → X} {y : E → Y} {p : X × X} :
    p ∈ forks x y ↔ ∃ a b, x a = p.1 ∧ x b = p.2 ∧ y a = y b :=
  by simp only [forks,mem_filter,mem_univ,true_and]

def degree (x : E → X) (i : X) : ℚ := ((univ.filter fun a => x a = i).card : ℚ)

omit [Fintype X] in
theorem degree_pos (x : E → X) (a : E) : 0 < degree x (x a) := by
  unfold degree
  norm_cast
  exact card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

omit [Fintype Y] in
theorem count_one (x : E → X) (y : E → Y)
    (hi : ∀ a b, x a = x b → y a = y b → a = b) :
    ∑ a, degree y (y a) / degree x (x a) ≤ ((forks x y).card:ℚ) := by
  rw [← sum_fiberwise _ x,card_eq_sum_card_fiberwise
    (f := Prod.fst) (t := univ) (s := forks x y) (fun _ _ => mem_univ _),Nat.cast_sum]
  refine sum_le_sum fun i _ => ?_
  let t := (forks x y).filter fun p => p.1 = i
  let s := univ.filter fun a => x a = i
  by_cases hs : s.Nonempty
  · have hn : 0 < degree x i := by
      unfold degree
      exact_mod_cast (show 0 < s.card from card_pos.mpr hs)
    calc
      _ ≤ ∑ _a ∈ s, (t.card:ℚ) / degree x i := by
        refine sum_le_sum fun a ha => ?_
        have ha' := (mem_filter.mp ha).2
        rw [ha']
        apply div_le_div_of_nonneg_right _ hn.le
        unfold degree
        norm_cast
        apply card_le_card_of_injOn (fun b => (i,x b))
        · intro b hb
          exact mem_filter.mpr ⟨mem_forks.mpr ⟨a,b,ha',rfl,(mem_filter.mp hb).2.symm⟩,rfl⟩
        · intro a ha b hb h
          exact hi a b (congrArg Prod.snd h)
            ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
      _ = _ := by
        rw [sum_const,nsmul_eq_mul]
        change degree x i * ((t.card:ℚ)/degree x i) = _
        rw [mul_div_cancel₀ _ hn.ne']
  · rw [show (univ.filter fun a => x a = i) = ∅ from not_nonempty_iff_eq_empty.mp hs,sum_empty]
    positivity

theorem count_forks (x : E → X) (y : E → Y)
    (hi : ∀ a b, x a = x b → y a = y b → a = b) :
    2 * Fintype.card E ≤ (forks x y).card + (forks y x).card := by
  suffices 2 * (Fintype.card E:ℚ) ≤ ((forks x y).card:ℚ) + ((forks y x).card:ℚ) by
    exact_mod_cast this
  apply le_trans _ (add_le_add (count_one x y hi)
    (count_one y x (fun a b e f => hi a b f e)))
  rw [← sum_add_distrib, show 2*(Fintype.card E:ℚ) = ∑ _ : E, (2:ℚ) by simp [mul_comm]]
  apply sum_le_sum
  intro a _
  have hx := degree_pos x a
  have hy := degree_pos y a
  rw [div_add_div _ _ hx.ne' hy.ne',le_div_iff₀ (mul_pos hx hy)]
  nlinarith [sq_nonneg (degree x (x a) - degree y (y a))]

end A57.Search
end
