import A57.Peak.Complement

/-!
# All columns vanishing at a common level have the same squares
-/
set_option autoImplicit false
noncomputable section
namespace A57.Peak
open Finset Matrix
open scoped Classical

open A57.Order A57.Order.RootCode
variable {V : Type*} [Fintype V] [DecidableEq V] {C : RootCode V} {z : V → ℝ}
  (h : C.Keep z)

theorem normalized (C : RootCode V) (i : V) : ∑ u, C.frame u i ^ 2 = 1 := by
  have he := congrArg (fun M : Matrix V V ℝ => M i i) C.orthogonal
  simpa [Matrix.mul_apply,sq] using he

def slope (C : RootCode V) (i : V) := C.frame C.b i ^ 2 - C.frame C.a i ^ 2

theorem change_level (i u v : V) :
    C.frame u i ^ 2 - C.frame v i ^ 2 =
    ((levels h u:ℝ) - levels h v) * slope C i := by
  simp only [slope,point_mul,mul_pow]
  linear_combination (C.p i)^2 * (levels_spec h u).2.2 i -
    (C.p i)^2 * (levels_spec h v).2.2 i

include h in
theorem varies {w i : V} (hw : C.frame w i = 0) : slope C i ≠ 0 := by
  intro hz
  have h0 (u : V) : C.frame u i ^ 2 = 0 := by
    have he := change_level h i u w
    rwa [hw,hz,zero_pow (by decide : 2 ≠ 0),sub_zero,mul_zero] at he
  have he := normalized C i
  simp only [h0,sum_const_zero] at he
  exact zero_ne_one he

include h in
theorem profile {w i j : V} (hi : C.frame w i = 0) (hj : C.frame w j = 0) (u : V) :
    C.frame u i ^ 2 = C.frame u j ^ 2 := by
  have eq (v : V) :
      C.frame u i ^ 2 * C.frame v j ^ 2 = C.frame u j ^ 2 * C.frame v i ^ 2 := by
    have h1 := change_level h i u w
    have h2 := change_level h i v w
    have h3 := change_level h j u w
    have h4 := change_level h j v w
    simp only [hi,hj,zero_pow (by decide : 2 ≠ 0),sub_zero] at h1 h2 h3 h4
    rw [h1,h2,h3,h4]
    ring
  have he := sum_congr (s₁ := univ) rfl (fun v _ => eq v)
  rwa [← Finset.mul_sum,← Finset.mul_sum,normalized,normalized,mul_one,mul_one] at he

theorem mass {i : V} (hi : Hits h i) {t : Level h} (ht : size h t = 1)
    {j : V} (hj : j ∈ rest C i) (u : V) :
    size h (index h u) * ((rest C i).card * C.frame u j ^ 2) =
      (size h (index h u):ℝ)-1 := by
  have he := norm_rest h hi u
  have eq (k : V) (hk : k ∈ rest C i) := profile h
    (absent h hi ht hk) (absent h hi ht hj) u
  rwa [sum_congr rfl eq,sum_const,nsmul_eq_mul] at he

end A57.Peak
end
