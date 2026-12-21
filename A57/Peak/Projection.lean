import A57.Peak.Block

/-!
# Each signed level is one dimension of the projection
-/
set_option autoImplicit false
noncomputable section
namespace A57.Peak
open Finset Matrix
open scoped Classical

open A57.Order A57.Order.RootCode
variable {V : Type*} [Fintype V] [DecidableEq V] {C : RootCode V} {z : V → ℝ}
  (h : C.Keep z)

theorem sum_level (i u : V) (t : Level h) :
    ∑ v ∈ group h t, proj C i u v * C.point v i =
    size h t * proj C i u (pick h t) * C.point (pick h t) i := by
  have he (v) (hv : v ∈ group h t) :
      proj C i u v * C.point v i = proj C i u (pick h t) * C.point (pick h t) i := by
    rw [right h i u v,signed h i v,(member h).mp hv]
    rcases plus_minus h i v with hs|hs <;> simp [hs]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,mul_assoc]
  rfl

theorem component {i : V} (hi : Hits h i) (a b : Level h) :
    size h b * proj C i (pick h a) (pick h b) = if b = a then 1 else 0 := by
  choose f hf using fun t => projected h i (pick h a) (pick h t)
  let g (t : Level h) : ℚ := size h t * f t
  have he (t : Level h) : (g t:ℝ) = size h t * proj C i (pick h a) (pick h t) := by
    simp only [g,Rat.cast_mul,Rat.cast_natCast,hf]
  have hs : ∑ t, (g t:ℝ) * C.point (pick h t) i = C.point (pick h a) i := by
    simp only [he,← sum_level h,total h,fix_col,idempotent,if_true,one_mul]
  rw [← he,compare h hi a g hs b]
  split <;> simp

theorem formula {i : V} (hi : Hits h i) (u v : V) :
    size h (index h v) * proj C i u v =
      if index h v = index h u then (sign h i u : ℝ) * sign h i v else 0 := by
  rw [right h i u v,symm i u,right h i (pick h (index h v)) u,symm i (pick h (index h v))]
  have he := component h hi (index h u) (index h v)
  by_cases hq : index h v = index h u
  · rw [if_pos hq] at he ⊢
    linear_combination (sign h i u : ℝ) * sign h i v * he
  · rw [if_neg hq] at he ⊢
    linear_combination (sign h i u : ℝ) * sign h i v * he

theorem diag {i : V} (hi : Hits h i) (u : V) :
    size h (index h u) * proj C i u u = 1 := by
  rw [formula h hi,if_pos rfl]
  rcases plus_minus h i u with hs|hs <;> simp [hs]

end A57.Peak
end
