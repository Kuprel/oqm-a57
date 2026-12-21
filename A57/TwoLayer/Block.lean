import Witness.DoubleStates
import Witness.Signals

/-!
# The two-by-two block used by both constructions

The trace and discriminant identify a block. Oddness of the off-diagonal
entry and of the diagonal difference makes its roots irrational.
-/
set_option autoImplicit false
noncomputable section
namespace A57.TwoLayer
open Finset Matrix A57.Witness.Double
open scoped Classical

def key (a b d : ℤ) : ℤ × ℤ := (2*a+d,d^2+(2*b)^2)

def Bit (a : ℤ) : Prop := a = 0 ∨ a = 1

def indicator (s : ℤ) : ℤ := if s = 1 then 0 else 1

theorem binary {s d : ℤ} (h : |s|=1) (hd : d = 0 ∨ d = s) :
    Bit (indicator s+d) := by
  rcases (show s = 1 ∨ s = -1 by simpa only [abs_eq (by decide : (0:ℤ) ≤ 1)] using h) with rfl|rfl <;>
    rcases hd with rfl|rfl <;> simp [Bit,indicator]

def triple (a b d : ℤ) := twoBlock (2*a+d) d (2*b)

theorem entries (a b d : ℤ) : triple a b d = !![(a:ℝ),b;b,(a:ℝ)+d] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [triple,twoBlock]
  ring

theorem square_odd {a : ℤ} (ha : a%2=1) : a^2%8=1 := by
  have hh : a = 2*(a/2)+1 := by omega
  have h : a^2 = 4*(a/2)*((a/2)+1)+1 := by
    generalize h : a/2 = b at *
    rw [hh]
    ring
  have hp : ∃ y : ℤ, (a/2)*((a/2)+1) = 2*y := by
    rcases (show (a/2)%2 = 0 ∨ (a/2)%2 = 1 by omega) with he|he
    · refine ⟨(a/2/2)*((a/2)+1),?_⟩
      rw [← mul_assoc 2,mul_comm (2:ℤ),show (a/2/2)*2 = a/2 by omega]
    · refine ⟨(a/2)*((a/2+1)/2),?_⟩
      rw [mul_left_comm (2:ℤ),show 2*((a/2+1)/2) = a/2+1 by omega]
  obtain ⟨y,hy⟩ := hp
  rw [h,mul_assoc,hy]
  omega

theorem nonsquare {b d : ℤ} (hb : b%2=1) (hd : d%2=1) :
    ¬ IsSquare (d^2+(2*b)^2) := by
  rintro ⟨x,hx⟩
  rw [← sq,mul_pow,show (2:ℤ)^2 = 4 by decide] at hx
  have h := square_odd hb
  have h' := square_odd hd
  have hs : x%2=1 := by
    by_contra hh
    have he : x=2*(x/2) := by omega
    have : x^2=4*(x/2)^2 := by
      generalize hq : x/2 = q at *
      rw [he]; ring
    omega
  have := square_odd hs
  omega

open Polynomial in
/-- For both two-layer constructions the same quadratic proves the
upper bound. No other graph or degree theorem is needed. -/
theorem degree_of_block {x : ℝ} {t d : ℤ}
    (h : (2*x-(t:ℝ))^2 = (d:ℝ)) (irr : ∀ q : ℚ, algebraMap ℚ ℝ q ≠ x) :
    (minpoly ℚ x).natDegree = 2 := by
  let p : ℚ[X] := C (4:ℚ) * X^2 + C (-4*(t:ℚ)) * X + C ((t:ℚ)^2-(d:ℚ))
  have hd : p.natDegree = 2 := natDegree_quadratic (by norm_num)
  have hn : p ≠ 0 := by intro e; simp [e] at hd
  have he : aeval x p = 0 := by
    simp [p]
    linarith
  have hi : IsAlgebraic ℚ x := ⟨p,hn,he⟩
  have hp := minpoly.natDegree_pos hi.isIntegral
  have hb := natDegree_le_of_dvd (minpoly.dvd ℚ x he) hn
  by_contra hne
  obtain ⟨q,hq⟩ := minpoly.natDegree_eq_one_iff.mp
    (show (minpoly ℚ x).natDegree = 1 by omega)
  exact irr q hq

end A57.TwoLayer
end
