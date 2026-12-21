import A57.Sizes.Anchored
import A57.Sizes.Zeros
import A57.Sizes.Height

/-!
# An explicit array of integers indexed by the order
-/
set_option autoImplicit false
noncomputable section
namespace A57.Sizes
open Finset Matrix
open scoped Classical

variable {n : ℕ}

abbrev Pair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

def slot (e : Pair n) := e.val.1.val * n + e.val.2.val

theorem slot_injective : Function.Injective (@slot n) := by
  intro i j he
  have ha : i.val.1.val ≤ j.val.1.val := by
    by_contra! h
    have ht := Nat.mul_le_mul_right n h
    rw [Nat.succ_mul] at ht
    unfold slot at he
    omega
  have hb : j.val.1.val ≤ i.val.1.val := by
    by_contra! h
    have ht := Nat.mul_le_mul_right n h
    rw [Nat.succ_mul] at ht
    unfold slot at he
    omega
  have hc := ha.antisymm hb
  unfold slot at he
  rw [hc] at he
  exact Subtype.ext (Prod.ext (Fin.ext hc) (Fin.ext (Nat.add_left_cancel he)))

def array (x : Pair n → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  of fun i j => if h : i < j then x ⟨(i,j),h⟩ else
    if h : j < i then x ⟨(j,i),h⟩ else 0

theorem symmetric (x : Pair n → ℤ) (i j : Fin n) : array x i j = array x j i := by
  rcases lt_trichotomy i j with h|rfl|h
  · simp [array,h,h.not_gt]
  · rfl
  · simp [array,h,h.not_gt]

theorem small {E : Type*} [Fintype E] [DecidableEq E] (f : Fn E) (c : Prop) [Decidable c]
    (h : Bound 1 1 f) : Bound 1 1 (fun x => if c then f x else 0) := by
  by_cases hc : c
  · simpa [hc] using h
  · simp only [hc,↓reduceIte]
    exact (Bound.const 0).raise (by decide) (by decide)

theorem array_entry (i j : Fin n) : Bound 1 1 (fun x => array x i j) := by
  by_cases h : i < j
  · simp only [array,of_apply,h,↓reduceDIte]
    exact Bound.var _
  by_cases e : j < i
  · simp only [array,of_apply,h,e,↓reduceDIte]
    exact Bound.var _
  simp only [array,of_apply,h,e,↓reduceDIte]
  exact (Bound.const 0).raise (by decide) (by decide)

theorem cross_small (i j : Fin n × Fin n) : Bound 1 2 (fun x => cross (array x) i j) :=
  (small _ _ (array_entry _ _)).sub (small _ _ (array_entry _ _))

theorem wide_small (i : Fin n × Fin n) (j : (Fin n × Fin n) ⊕ Fin n) :
    Bound 1 2 (fun x => wide (array x) i j) := by
  cases j with
  | inl j => exact cross_small i j
  | inr j =>
    change Bound 1 2 (fun _ : Pair n → ℤ => if j = i.1 ∧ j = i.2 then 1 else 0)
    split <;> exact (Bound.const _).raise (by decide) (by decide)

theorem anchor_small (o : Fin n) (i : Fin n × Fin n) (j : Fin n) :
    Bound 1 2 (fun x => anchored o (array x) i j) := by
  by_cases hi : i.1 = i.2
  · simp only [anchored,of_apply,if_pos hi]
    by_cases he : j = o <;> simp only [he,↓reduceIte] <;>
      exact (Bound.const _).raise (by decide) (by decide)
  · simp only [anchored,of_apply,if_neg hi]
    exact (small _ _ (array_entry _ _)).sub (small _ _ (array_entry _ _))

end A57.Sizes
end
