import A57.Hankel.Counting
import A57.Hankel.Spanning

/-!
# Comparing the executable counts with the spectral construction

Taking a maximum includes words with no valid pivots. At a word with
one nonsingular pivot, the value there already equals the maximum.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Hankel
open Matrix Finset A57.Boundary
open scoped Classical Nat
variable {V : Type*} [Fintype V] [LinearOrder V]

theorem top_eq (w : Word V) : top w = Boundary.multiplicity w := by
  unfold top
  refine le_antisymm (Finset.sup_le fun p _ => ?_) ?_
  · by_cases h : (form w p false).det = 0
    · rw [singular h]; exact Nat.zero_le _
    · exact (count_eq h).le
  · by_cases h : 0 < Boundary.multiplicity w
    · obtain ⟨p,hd⟩ := exists_pivot w h
      exact (count_eq hd).symm.le.trans (le_sup (f := count w) (mem_univ p))
    · omega

theorem at_pivot {w : Word V} {p : Pivots V} (hd : (form w p false).det ≠ 0) :
    top w = count w p := (top_eq w).trans (count_eq hd).symm

theorem marked_count (w : Word V) :
    Nat.card ↥(marked (decode w)) = top w * (Fintype.card V)! := by
  rw [top_eq,Boundary.labelled_count]

theorem orderSum_eq (V : Type*) [Fintype V] [LinearOrder V] :
    orderSum V = Boundary.number V := sum_congr rfl fun _ _ => top_eq _

end A57.Hankel
end
