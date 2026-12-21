import A57.Peak.Hole

/-!
# Divisibility from orthogonality of two rows of a state class
-/
set_option autoImplicit false
noncomputable section
namespace A57.Peak
open Finset Matrix
open scoped Classical

open A57.Order A57.Order.RootCode
variable {V : Type*} [Fintype V] [DecidableEq V] {C : RootCode V} {z : V → ℝ}
  (h : C.Keep z)

variable {h}
namespace Hole
variable (H : Hole h)


theorem product (t : Level h) (u : V) (hu : index h u = t)
    (k : V) (hk : k ∈ rest C H.i) :
    C.frame (pick h t) k * C.frame u k =
      C.frame (pick h t) H.j ^ 2 * sign h k u := by
  rw [← profile h (absent h H.hit H.single hk) (absent h H.hit H.single H.residual)]
  simp only [point_mul]
  rw [signed h k u,hu]
  ring

theorem divides (t : Level h) (ht : t ≠ H.t) : weight h t ∣ H.len := by
  obtain ⟨u,hu,hu'⟩ := exists_mem_ne (H.large t ht) (pick h t)
  have hidx := (member h).mp hu
  have he := sum_rest H.i (pick h t) u (C := C)
  rw [if_neg hu'.symm,sum_congr rfl (H.product t u hidx),← Finset.mul_sum,
    ← Int.cast_sum] at he
  let s := ∑ k ∈ rest C H.i, sign h k u
  have hr := row h H.hit t u
  rw [if_pos hidx] at hr
  have hg : (H.len:ℝ) * sign h H.i u + (weight h t:ℝ) * s = 0 := by
    unfold s
    linear_combination (size h t:ℝ) * H.len * he - (H.len:ℝ) * hr - (s:ℝ) * H.equation t
  have hi : (H.len:ℤ) * sign h H.i u + (weight h t:ℤ) * s = 0 := by exact_mod_cast hg
  suffices (weight h t:ℤ) ∣ H.len by exact_mod_cast this
  rcases plus_minus h H.i u with hp|hp <;> rw [hp] at hi
  · exact ⟨-s,by rw [mul_neg]; linarith⟩
  · exact ⟨s,by linarith⟩

theorem odd_weight (t : Level h) (ht : t ≠ H.t) : Odd (weight h t) := by
  have he := H.even t ht
  have hl := H.large t ht
  rw [Nat.odd_iff,weight]
  rw [Nat.even_iff] at he
  omega

end Hole

end A57.Peak
end
