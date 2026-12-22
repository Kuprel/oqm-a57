import A57.TwoLayer.Grow
import A57.TwoLayer.Recover

/-!
# Completing the two internal edge tables
-/
set_option autoImplicit false
noncomputable section
namespace A57.TwoLayer
open Finset Matrix
open scoped Classical

open SpectralMixing A57.Witness A57.Witness.Word A57.Witness.Double
variable {X : Type} [Fintype X] [DecidableEq X]

variable {F : Frame X}

theorem Reads.j (F : Frame X) :
    Reads F (fun _ _ => 1) (fun u => if u=F.origin then (Fintype.card X:ℤ) else 0) := by
  intro x u
  simpa using F.total x u

def boost (F : Frame X) (u : Plane × X) : ℤ :=
  if u=(F.extend 2).origin then 2*(Fintype.card X:ℤ) else 0

/-- Convert signs to bits by (J - S) / 2. The two constructions differ
only in the size of the contribution from the constant column. -/
theorem Reads.indicator_of_size {S : Table X} {a : X → ℤ} (m : ℤ)
    (hm : (Fintype.card X : ℤ) = 2 * m)
    (h : Reads F S (fun u => 2 * a u)) (hs : ∀ x y, |S x y| = 1) :
    Reads F (fun x y => indicator (S x y))
      (fun u => (if u = F.origin then m else 0) - a u) := by
  apply Reads.cancel
  refine ((Reads.j F).minus h).congr ?_ |>.same ?_
  · intro u
    rw [hm]
    split_ifs <;> ring
  · intro x y
    rcases (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp (hs x y) with e|e <;>
      simp [indicator, e]

theorem Reads.indicate {S : Table (Plane × X)} {a : Plane × X → ℤ}
    (h : Reads (F.extend 2) S (fun u => 2*a u)) (hs : ∀ x y, |S x y| = 1) :
    Reads (F.extend 2) (fun x y => indicator (S x y)) (fun u => boost F u - a u) := by
  refine Reads.indicator_of_size (2 * (Fintype.card X : ℤ)) ?_ h hs
  rw [four_card, Nat.cast_mul, Nat.cast_ofNat]
  ring

namespace Seed
variable (P : Seed X)

def diff (x y : Plane × X) :=
  P.grow.D x y + shift (deltaAt right) x y

theorem diff_loop (x : Plane × X) : P.diff x x = 0 := by
  have hn : Word.zero _ ≠ right := by decide
  simp [diff,shift,deltaAt,hn,(P.grow.loop _).2.2]

theorem diff_toggle (x y : Plane × X) :
    P.diff x y = 0 ∨ P.diff x y = P.grow.S x y := by
  by_cases e : x.2=y.2 ∧ Word.add x.1 y.1=right
  · obtain ⟨he,hw⟩ := e
    have r : right ≠ left := by decide
    have h : bend right = 1 := rfl
    have hz : right ≠ Word.zero _ := by decide
    simp [diff,grow,shift,raise,carry,deltaAt,hw,he,h,hz,r,(P.loop _).1]
  · have hd : shift (deltaAt right) x y = 0 := by
      by_cases he : x.2=y.2
      · have hn : Word.add x.1 y.1 ≠ right := fun r => e ⟨he,r⟩
        simp [shift,deltaAt,hn]
      · simp [shift,deltaAt,he]
    simpa [diff,hd] using P.grow.toggle x y

theorem diff_sym : Sym P.diff := by
  intro x y
  simp only [diff,P.grow.sym.2.2 x y,shift,deltaAt,Word.comm x.1 y.1,
    eq_comm (a:=x.2) (b:=y.2)]

end Seed

end A57.TwoLayer
end
