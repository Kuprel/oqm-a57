import A57.TwoLayer.Block
import Witness.Doubling

/-!
# Two-layer graphs in a flat basis
-/
set_option autoImplicit false
noncomputable section
namespace A57.TwoLayer
open Finset Matrix
open scoped Classical

open SpectralMixing A57.Witness A57.Witness.Word A57.Witness.Double
variable {X : Type} [Fintype X] [DecidableEq X]

structure Frame (X : Type) [Fintype X] [DecidableEq X] where
  basis : Flat X
  origin : X
  fixed : ∀ x y, basis.U x origin = basis.U y origin

abbrev Table (X : Type) := X → X → ℤ

def Reads (F : Frame X) (S : Table X) (a : X → ℤ) : Prop :=
  ∀ x u, (∑ y, (S x y:ℝ) * F.basis.U y u) = F.basis.U x u * (a u:ℝ)

def Sym (S : Table X) : Prop := ∀ x y, S x y = S y x

theorem Frame.ne (F : Frame X) (x u : X) : F.basis.U x u ≠ 0 := by
  intro h
  exact F.basis.nonzero (by simpa [h] using (F.basis.constant x u).symm)

theorem Frame.total (F : Frame X) (x u : X) :
    ∑ y, F.basis.U y u =
      F.basis.U x u * (if u = F.origin then (Fintype.card X:ℝ) else 0) := by
  by_cases e : u = F.origin
  · subst u
    simpa [nsmul_eq_mul,mul_comm] using
      (sum_congr (s₁ := univ) (s₂ := univ) rfl (fun y _ => F.fixed y x))
  · have h := congrArg (fun M : Matrix X X ℝ => M F.origin u) F.basis.ortho
    simp only [Matrix.mul_apply,transpose_apply,one_apply,if_neg (Ne.symm e)] at h
    rw [if_neg e,mul_zero]
    apply mul_left_cancel₀ (F.ne x F.origin)
    rw [mul_zero,mul_sum,← h]
    exact sum_congr rfl fun y _ => by rw [F.fixed y x]

structure Board (X : Type) [Fintype X] [DecidableEq X] where
  F : Frame X
  f : Table X
  g : Table X
  d : Table X
  binary : ∀ x y, Bit (f x y) ∧ Bit (g x y) ∧ Bit (f x y + d x y)
  loop : ∀ x, f x x = 0 ∧ d x x = 0
  sym : Sym f ∧ Sym g ∧ Sym d
  a : X → ℤ
  b : X → ℤ
  h : X → ℤ
  action : Reads F f a ∧ Reads F g b ∧ Reads F d h
  odd : ∀ u, b u%2 = 1 ∧ h u%2 = 1
  unique : Function.Injective fun u => key (a u) (b u) (h u)

/-- Fix the size of the nonzero differences once for a whole family.
Mixing the two values in a single table would spoil the decoding. -/
def Short (w d : ℤ) : Prop := d = 0 ∨ d = w ∨ d = -w

/-- The widths for which the block polynomial still reveals the difference:
the squares of 1, w-1 and w+1 are distinct modulo 32. -/
def Wide (w : ℤ) : Prop := w%8=4 ∨ w%16=6 ∨ w%16=10

structure Seed (X : Type) [Fintype X] [DecidableEq X] where
  F : Frame X
  S : Table X
  T : Table X
  D : Table X
  signs : ∀ x y, |S x y| = 1 ∧ |T x y| = 1
  sym : Sym S ∧ Sym T ∧ Sym D
  toggle : ∀ x y, D x y = 0 ∨ D x y = S x y
  loop : ∀ x, S x x = 1 ∧ T x x = 1 ∧ D x x = 0
  a : X → ℤ
  b : X → ℤ
  h : X → ℤ
  action : Reads F S (fun u => 2*a u) ∧ Reads F T (fun u => 2*b u) ∧ Reads F D h
  even : Even (Fintype.card X)
  width : ℤ
  allowed : Wide width
  small : ∀ u, Short width (h u)
  bound : ∀ u, 2*|a u| < (Fintype.card X:ℤ)
  odd : ∀ u, a u%2 = 1 ∧ b u%2 = 1
  unique : Function.Injective fun u => ((a u,b u),h u)

end A57.TwoLayer
end
