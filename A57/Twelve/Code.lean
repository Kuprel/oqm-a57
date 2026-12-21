import A57.Powers.Tables
import A57.Twelve.Mark
import A57.TwoLayer.Edges

/-!
# From an integer code to binary edge matrices
-/
set_option autoImplicit false
noncomputable section
namespace A57.Twelve
open Finset Matrix
open scoped Classical

open SpectralMixing A57.Witness A57.Witness.Word A57.Witness.Double
open A57.TwoLayer
variable {X : Type} [Fintype X] [DecidableEq X]

variable {n : ℕ} (H : Hadamard X)
abbrev Code (n : ℕ) (X : Type) := Word n → Mark X

namespace Code

def frame (n : ℕ) := (Mark.basis H).extend n

def raw (L : Code n X) := shift (fun z => Mark.point H (L z))

def wave (q : ℕ) (L : Code n X) (u : Word n × X) :=
  Powers.fast (fun z => Mark.val q (L z) u.2) u.1

theorem action (L : Code n X) :
    Reads (frame H n) (raw H L) (fun u => 2*wave H.q L u) := by
  refine (Reads.shifted _ _ (fun z => Mark.reads H (L z))).congr ?_
  intro u
  simp only [wave,Powers.fast_eq,fourier,mul_sum]
  exact sum_congr rfl fun z _ => by ring

abbrev Legal (L : Code n X) := ∀ w, (L w).Good

abbrev Loop (L : Code n X) :=
  (L (Word.zero _)).pol - 2*(L (Word.zero _)).adj = 1

theorem diag {L : Code n X} (h : Loop L) (x) : raw H L x x = 1 := by
  simpa [raw,shift,Mark.diag] using h

theorem symmetric (L : Code n X) : Sym (raw H L) :=
  Sym.shifted fun z => Mark.symmetric H (L z)

theorem sign {L : Code n X} (h : Legal L) (x y) : |raw H L x y| = 1 :=
  Mark.is_sign H (h _) _ _

def edges (L : Code n X) : Table (Word n × X) :=
  fun x y => TwoLayer.indicator (raw H L x y)

def amount (q : ℕ) (j : X) (L : Code n X) (u : Word n × X) :=
  (if u = (Word.zero _,j) then (2:ℤ)^n*q else 0) - wave q L u

theorem action_edges {L : Code n X} (h : Legal L) :
    Reads (frame H n) (edges H L) (amount H.q H.unit L) := by
  apply Reads.cancel
  refine ((Reads.j (frame H n)).minus (action H L)).congr ?_ |>.same ?_
  · intro u
    rw [Fintype.card_prod,Word.card,H.size]
    change (if u=(Word.zero _,H.unit) then _ else _) - _ = _
    unfold amount
    push_cast
    split_ifs <;> ring
  · intro x y
    have he := sign H h x y
    rcases (show raw H L x y = 1 ∨ raw H L x y = -1 by
      simpa only [abs_eq (by decide : (0:ℤ) ≤ 1)] using he) with e|e <;>
        simp [edges,TwoLayer.indicator,e]

theorem action_diff {L R : Code n X} (h : Legal L) (k : Legal R) :
    Reads (frame H n) (fun x y => edges H R x y - edges H L x y)
      (fun u => wave H.q L u - wave H.q R u) := by
  refine ((action_edges H k).minus (action_edges H h)).congr ?_
  intro u
  unfold amount
  ring

theorem edge_sym (L : Code n X) : Sym (edges H L) :=
  fun x y => congrArg TwoLayer.indicator (symmetric H L x y)

theorem diff_sym (L R : Code n X) : Sym (fun x y => edges H R x y - edges H L x y) := by
  intro x y
  simp only [edge_sym H R x y,edge_sym H L x y]

theorem closed {L : Code n X} (h : Loop L) (x) : edges H L x x = 0 := by
  simp [edges,TwoLayer.indicator,diag H h]

theorem toggle {L R : Code n X} (h : Legal L) (x y) :
    edges H R x y - edges H L x y = 0 ∨ edges H R x y - edges H L x y = raw H L x y := by
  have he := sign H h x y
  unfold edges TwoLayer.indicator
  rcases (show raw H L x y = 1 ∨ raw H L x y = -1 by
    simpa only [abs_eq (by decide : (0:ℤ) ≤ 1)] using he) with e|e <;>
      by_cases hr : raw H R x y = 1 <;> simp [e,hr]

end Code

end A57.Twelve
end
