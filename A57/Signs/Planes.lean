import A57.Signs.Supply
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed

/-!
# Two signed columns give an invariant plane

At a noninteger eigenvalue the two amplitudes are linearly independent
over the rationals. Thus both integer coefficients are constant on each
side, and the two supported parts form an invariant plane.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Signs
open Matrix Finset SpectralMixing A57.Order
open scoped Classical

open Polynomial in
theorem rational_root {x y c : ℤ} {t : ℝ}
    (h : (t-x)*(t-y) = c) (r : ℚ) (hr : t = r) : whole t := by
  have hp : IsIntegral ℤ r := by
    refine ⟨(X-C x)*(X-C y)-C c,((monic_X_sub_C _).mul (monic_X_sub_C _)).sub_of_left ?_,?_⟩
    · apply lt_of_le_of_lt degree_C_le
      rw [degree_mul,degree_X_sub_C,degree_X_sub_C]
      norm_num
    · change aeval r ((X-C x)*(X-C y)-C c) = 0
      apply (Rat.cast_inj (α := ℝ)).mp
      simp [← hr,h]
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hp
  exact ⟨z,by rw [hr,← hz]; simp⟩

namespace Sides
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : Modes (G.adjMatrix ℝ)}
  (S : Sides D) {i : V}

include S in
theorem not_rational (hi : ¬ whole (D.energy i)) (q : ℚ) : D.energy i ≠ q := by
  intro h
  exact hi (rational_root (x := S.block i false false) (y := S.block i true true)
    (c := S.block i false true * S.block i true false) (by rw [Int.cast_mul,S.quadratic]) q h)

theorem independent (hi : ¬ whole (D.energy i)) {x y : ℤ}
    (he : x * S.amp i false + y * S.amp i true = 0) : x = 0 ∧ y = 0 := by
  have hy : y = 0 := by
    by_contra hn
    let r := (S.block i false false : ℚ) - S.block i false true * (x : ℚ) / y
    apply S.not_rational hi r
    unfold r
    push_cast
    have hn' : (y : ℝ) ≠ 0 := by exact_mod_cast hn
    apply mul_right_cancel₀ (S.sees hi false)
    field_simp
    linear_combination (y : ℝ) * S.on_rep i false + (S.block i false true : ℝ) * he
  rw [hy,Int.cast_zero,zero_mul,add_zero] at he
  exact ⟨Int.cast_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (S.sees hi false)),hy⟩

theorem constant (hi : ¬ whole (D.energy i)) (u : V) (b : Bool) :
    S.coeff i u b = S.block i (S.side u) b := by
  have e := (S.row i u).symm.trans (S.on_rep i (S.side u))
  have h := S.independent hi (x := S.coeff i u false - S.block i (S.side u) false)
    (y := S.coeff i u true - S.block i (S.side u) true) (by push_cast; linarith)
  cases b
  · exact sub_eq_zero.mp h.1
  · exact sub_eq_zero.mp h.2

theorem plane (hi : ¬ whole (D.energy i)) (u : V) (b : Bool) :
    ∑ v, G.adjMatrix ℝ v u * S.part i b v =
      S.block i false b * S.part i false u + S.block i true b * S.part i true u := by
  rw [S.apply_part,S.constant hi]
  cases h : S.side u <;> simp [part,h,mul_comm]

end Sides
end A57.Signs
end
