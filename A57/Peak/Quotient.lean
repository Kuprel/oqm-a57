import A57.Peak.Ground
import A57.Peak.Growth

/-!
# A geometric gap between distinct sizes in the same square class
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


theorem ratio {l x y : Level h} (hln : l ≠ H.t) (hx : x ∈ H.cluster l) (hy : y ∈ H.cluster l) :
    ∃ q : ℚ, C.frame (pick h x) H.j = C.frame (pick h y) H.j * (q:ℝ) := by
  obtain ⟨_,he⟩ := (H.in_cluster l _).mp hx
  obtain ⟨hy',hf⟩ := (H.in_cluster l _).mp hy
  have ht := (base h H.j).div_mem he hf
  have hl : value h H.j l ≠ 0 := (H.zero l).not.mpr hln
  rw [mul_div_mul_left _ _ hl,H.ground] at ht
  obtain ⟨q,hq⟩ := IntermediateField.mem_bot.mp ht
  have hn : value h H.j y ≠ 0 := (H.zero y).not.mpr hy'
  have hq' := (div_eq_iff hn).mp hq.symm
  refine ⟨q,?_⟩
  have heq := congrArg Subtype.val hq'
  simp [value,root_val] at heq
  rw [point_mul,point_mul,heq]
  ring

theorem spaced (l : Level h) (hl : l ≠ H.t) : Spaced (weight h) (H.cluster l) := by
  intro x hx y hy hn hle
  have hx' := H.large x ((H.in_cluster l _).mp hx).1
  have hy' := H.large y ((H.in_cluster l _).mp hy).1
  have hne := H.inj.ne hn
  unfold weight at hle ⊢
  obtain ⟨q,hq⟩ := H.ratio hl hx hy
  refine spacing hx' (by omega) q ?_
  have he := H.equation x
  have hf := H.equation y
  rw [weight_cast,hq,mul_pow] at he
  rw [weight_cast] at hf
  linear_combination -(size h y:ℝ) * he + (size h x:ℝ) * (q:ℝ)^2 * hf

end Hole

end A57.Peak
end
