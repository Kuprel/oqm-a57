import A57.TwoLayer.Read

/-!
# The two new coordinates and their transforms
-/
set_option autoImplicit false
noncomputable section
namespace A57.TwoLayer
open Finset Matrix
open scoped Classical

open SpectralMixing A57.Witness A57.Witness.Word A57.Witness.Double
variable {X : Type} [Fintype X] [DecidableEq X]

open A57.Witness.Signals

abbrev Plane := Word 2

def digits (a b : Bool) : Plane := bit a (bit b nil)
def left := digits true false
def right := digits false true
def bend : Plane → ℤ | bit a (bit b nil) => sign a b

theorem plane (w : Plane) : ∃ a b, w = digits a b := by
  cases w with | bit a w =>
    cases w with | bit b w =>
      cases w
      exact ⟨a,b,rfl⟩

@[simp] theorem bend_digits (a b : Bool) : bend (digits a b) = sign a b := rfl

@[simp] theorem bend_abs (w : Plane) : |bend w| = 1 := by
  obtain ⟨a,b,rfl⟩ := plane w
  simp

@[simp] theorem left_value (a b : Bool) : char (digits a b) left = pm a := by
  cases a <;> cases b <;> decide

@[simp] theorem right_value (a b : Bool) : char (digits a b) right = pm b := by
  cases a <;> cases b <;> decide

theorem bent (w : Plane) (r : ℤ) :
    fourier (fun z => bend z * (2*r)) w = 2 * (2*bend w*r) := by
  obtain ⟨a,b,rfl⟩ := plane w
  have he := tensor_sum (fun _ : Word 0 => 2*r) a b nil
  have ee : tensor (fun _ : Word 0 => 2*r) = fun z => bend z * (2*r) := by
    funext z
    obtain ⟨u,v,rfl⟩ := plane z
    rfl
  rw [ee] at he
  rw [digits,he]
  simp only [fourier,sum_zero,char,bend]
  ring

/-- The identity block at one displacement, for any number of new bits. -/
def deltaAt {n : ℕ} (w z : Word n) (x y : X) : ℤ :=
  if x=y then (if z=w then 1 else 0) else 0

def raise (S : Table X) (w z : Plane) (x y : X) :=
  bend z*S x y - 2*deltaAt w z x y

def next (a : X → ℤ) (w : Plane) (u : Plane × X) : ℤ :=
  2*bend u.1*a u.2-char u.1 w

def carry {n : ℕ} (D : Table X) (z : Word n) (x y : X) :=
  (if z = Word.zero _ then 1 else 0) * D x y

theorem Reads.tip {n : ℕ} (F : Frame X) (w : Word n) :
    Reads (F.extend n) (shift (deltaAt w)) (fun u => char u.1 w) := by
  refine (Reads.shifted _ (fun z _ => if z=w then 1 else 0)
    (fun _ => Reads.diagonal F _)).congr ?_
  intro u
  simp [fourier,mul_ite]

variable {F : Frame X}

theorem Reads.raise {S : Table X} {a : X → ℤ}
    (h : Reads F S (fun u => 2*a u)) (w : Plane) :
    Reads (F.extend 2) (shift (A57.TwoLayer.raise S w)) (fun u => 2*next a w u) := by
  have hd := Reads.shifted (fun z x y => bend z*S x y) (fun z u => bend z*(2*a u))
    (fun z => h.scale (bend z))
  refine (hd.minus ((Reads.tip F w).scale 2)).congr ?_
  intro u
  rw [bent]
  unfold next
  ring

theorem Reads.carry {n : ℕ} {D : Table X} {d : X → ℤ} (h : Reads F D d) :
    Reads (F.extend n) (shift (A57.TwoLayer.carry D)) (fun u => d u.2) := by
  refine (Reads.shifted _ (fun z u => (if z = Word.zero n then 1 else 0)*d u)
    (fun z => h.scale _)).congr ?_
  intro u
  simp [fourier,ite_mul,mul_ite,Word.symmetric u.1]

end A57.TwoLayer
end
