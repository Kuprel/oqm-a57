import A57.TwoLayer.Read

/-!
# A signed choice of one Hadamard column at each displacement
-/
set_option autoImplicit false
noncomputable section
namespace A57.Twelve
open Finset Matrix
open scoped Classical

open SpectralMixing A57.Witness A57.Witness.Word A57.Witness.Double
open A57.TwoLayer
variable {X : Type} [Fintype X] [DecidableEq X]

/-- The sign matrix is the signed outer product less twice the diagonal adjustment. -/
structure Mark (X : Type) where
  adj : ℤ
  pol : ℤ
  col : X

namespace Mark

abbrev Good (z : Mark X) : Prop :=
  (z.pol = 1 ∨ z.pol = -1) ∧ (z.adj = 0 ∨ z.adj = z.pol)

def basis (H : Hadamard X) : Frame X where
  basis := H.standard
  origin := H.unit
  fixed _ _ := by simp [Hadamard.standard,H.ones]

variable (H : Hadamard X)

def entry (x i : X) : ℤ := if H.C x i = 1 then 1 else -1

theorem cast_entry (x i : X) : (entry H x i:ℝ) = H.C x i := by
  rcases H.entry x i with e|e <;> norm_num [entry,e]

theorem sign_entry (x i : X) : entry H x i = 1 ∨ entry H x i = -1 := by
  unfold entry
  split <;> simp

def point (z : Mark X) : Table X := fun x y =>
  z.pol * entry H x z.col * entry H y z.col - (if x=y then 2*z.adj else 0)

def val (q : ℕ) (z : Mark X) (u : X) :=
  (if z.col=u then q*z.pol else 0)-z.adj

theorem diag (z : Mark X) (x : X) : point H z x x = z.pol-2*z.adj := by
  rcases sign_entry H x z.col with e|e <;> simp [point,e]

theorem is_sign {z : Mark X} (hz : z.Good) (x y : X) : |point H z x y| = 1 := by
  by_cases h : x=y
  · subst y
    rw [diag]
    rcases hz with ⟨h|h,d|d⟩ <;> rw [d,h] <;> decide
  · rcases sign_entry H x z.col with e|e <;> rcases sign_entry H y z.col with f|f <;>
      rcases hz.1 with p|p <;> simp [point,h,e,f,p]

theorem symmetric (z : Mark X) : Sym (point H z) := by
  intro x y
  simp only [point,eq_comm (a:=x) (b:=y)]
  ring

theorem reads (z : Mark X) : Reads (basis H) (point H z) (fun u => 2*val H.q z u) := by
  have h : Reads (basis H) (fun x y => z.pol * entry H x z.col * entry H y z.col)
      (fun u => 2*(if z.col=u then H.q*z.pol else 0)) := by
    intro x u
    have e (y : X) : (((z.pol * entry H x z.col * entry H y z.col:ℤ):ℝ) *
        (basis H).basis.U y u) =
        (z.pol * H.C x z.col * H.scale) * (H.C y z.col * H.C y u) := by
      simp only [basis,Hadamard.standard,of_apply,Int.cast_mul,cast_entry]
      ring
    simp only [e,← mul_sum,H.inner]
    by_cases hc : z.col=u
    · subst u
      simp [basis,Hadamard.standard]; ring
    · simp [hc]
  refine (h.minus (Reads.diagonal (basis H) (2*z.adj))).congr ?_
  intro u
  unfold val
  ring

end Mark

end A57.Twelve
end
