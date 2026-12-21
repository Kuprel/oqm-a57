import A57.Peak.Projection

/-!
# Every remaining column balances on every level it sees
-/
set_option autoImplicit false
noncomputable section
namespace A57.Peak
open Finset Matrix
open scoped Classical

open A57.Order A57.Order.RootCode
variable {V : Type*} [Fintype V] [DecidableEq V] {C : RootCode V} {z : V → ℝ}
  (h : C.Keep z)

theorem chosen (i : V) (t : Level h) : sign h i (pick h t) = 1 := by
  simp [sign]

theorem row {i : V} (hi : Hits h i) (t : Level h) (v : V) :
    size h t * proj C i (pick h t) v =
    if index h v = t then (sign h i v:ℝ) else 0 := by
  have he := formula h hi (pick h t) v
  rw [picked,chosen,Int.cast_one,one_mul] at he
  by_cases hv : index h v = t
  · rwa [hv] at he ⊢
  · rw [if_neg hv] at he ⊢
    have hp : (size h (index h v):ℝ) ≠ 0 := by exact_mod_cast (pos h _).ne'
    rw [(mul_eq_zero.mp he).resolve_left hp,mul_zero]

theorem balanced {i j : V} (hi : Hits h i) (hj : j ∈ rest C i) (t : Level h)
    (hn : C.point (pick h t) j ≠ 0) :
    ∑ u ∈ group h t, sign h i u * sign h j u = 0 := by
  have hz := fix_col i j (pick h t) (C := C)
  rw [idempotent,if_neg (mem_filter.mp hj).2,zero_mul] at hz
  have he := congrArg (fun z : ℝ => size h t * z) hz
  simp only [mul_zero,Finset.mul_sum,← mul_assoc,row h hi,ite_mul,zero_mul,← sum_filter] at he
  suffices (∑ u ∈ group h t, (sign h i u:ℝ) * sign h j u) = 0 by exact_mod_cast this
  apply mul_right_cancel₀ hn
  rw [zero_mul,Finset.sum_mul]
  refine Eq.trans ?_ he
  refine sum_congr rfl fun u hu => ?_
  rw [mul_assoc,signed h j u,(member h).mp hu]

theorem even_signs {I : Type*} (s : Finset I) (f : I → ℤ)
    (hp : ∀ x, f x = 1 ∨ f x = -1) (hs : ∑ x ∈ s, f x = 0) : Even s.card := by
  have he : Even (∑ x ∈ s, (1 - f x)) := by
    refine even_sum _ fun u _ => ?_
    rcases hp u with e|e <;> rw [e] <;> norm_num [Int.even_iff]
  rw [sum_sub_distrib,hs,sub_zero,sum_const,nsmul_eq_mul,mul_one] at he
  exact_mod_cast he

theorem even_seen {i j : V} (hi : Hits h i) (hj : j ∈ rest C i) (t : Level h)
    (hn : C.point (pick h t) j ≠ 0) : Even (size h t) := by
  refine even_signs _ _ (fun u => ?_) (balanced h hi hj t hn)
  rcases plus_minus h i u with hi'|hi' <;> rcases plus_minus h j u with hj'|hj' <;>
    simp [hi',hj']

end A57.Peak
end
