import A57.Spin.Panels
import Witness.Resolution

/-!
# Binary edges with a prescribed action in the label basis
-/
set_option autoImplicit false
noncomputable section
namespace A57.Spin
open Finset Matrix
open scoped Classical

open SpectralMixing A57.Witness
variable {l : ℕ} {X : Type} [Fintype X] [DecidableEq X]

abbrev Spot (X : Type) (l : ℕ) := X × Side l

structure Layout (X : Type) [Fintype X] [DecidableEq X] (l : ℕ) where
  axes : 2 ≤ l
  basis : Flat X
  inside : X → X → ℝ
  cross : Side l → Dir l → Bool → X → X → ℝ
  symmetric : ∀ x y, inside x y = inside y x
  zero : ∀ x, inside x x = 0
  binary : ∀ x y, inside x y = 0 ∨ inside x y = 1
  partner : ∀ v i b x y, cross v i b x y = cross (hop v.1 i,b) i v.2 y x
  bit : ∀ v i b x y, cross v i b x y = 0 ∨ cross v i b x y = 1
  offset : X → ℤ
  panel : X → Panel l
  equation : ∀ x u, (∑ y, inside x y * basis.U y u) = basis.U x u * offset u
  matching : ∀ x u v i b, (∑ y, cross v i b x y * basis.U y u) =
    basis.U x u * (panel u).coeff v i b
  separate : Function.Injective fun w : Spot X l => Panel.energy (offset w.1) (panel w.1) w.2
  trivial : ∃ u f, panel u = Panel.flat f
  active : ∃ u h d, panel u = Panel.bent h d ∧ ∀ i, d i ≠ 0

namespace Layout
variable (L : Layout X l)

def matrix : Matrix (Spot X l) (Spot X l) ℝ :=
  .of fun x y => (if y.2 = x.2 then L.inside x.1 y.1 else 0) +
    ∑ i, if y.2.1 = hop x.2.1 i then L.cross x.2 i y.2.2 x.1 y.1 else 0

theorem self (x y : X) (v : Side l) : L.matrix (x,v) (y,v) = L.inside x y := by
  simp only [matrix,of_apply]
  exact add_eq_left.mpr (sum_eq_zero fun i _ => if_neg (hop_ne L.axes v.1 i).symm)

theorem symmetric_matrix (x y : Spot X l) : L.matrix x y = L.matrix y x := by
  rcases x with ⟨x,v⟩
  rcases y with ⟨y,w⟩
  simp only [matrix,of_apply]
  congr 1
  · by_cases h : v = w
    · simp [h,L.symmetric x y]
    · simp [h,Ne.symm h]
  · refine sum_congr rfl fun i _ => ?_
    have hh : w.1 = hop v.1 i ↔ v.1 = hop w.1 i := by
      constructor <;> intro he <;> rw [he,hop_twice]
    by_cases h : w.1 = hop v.1 i
    · rw [if_pos h,if_pos (hh.mp h),L.partner,← h]
    · rw [if_neg h,if_neg (mt hh.mpr h)]

theorem binary_matrix (x y : Spot X l) : L.matrix x y = 0 ∨ L.matrix x y = 1 := by
  rcases x with ⟨x,v⟩
  rcases y with ⟨y,w⟩
  by_cases h : w = v
  · subst w
    rw [L.self]
    exact L.binary x y
  simp only [matrix,of_apply,if_neg h,zero_add]
  by_cases hp : ∃ i, w.1 = hop v.1 i
  · obtain ⟨i,hi⟩ := hp
    have hz (j : Dir l) (_ : j ∈ univ) (hj : j ≠ i) :
        (if w.1 = hop v.1 j then L.cross v j w.2 x y else 0) = 0 :=
      if_neg fun hx => hj (hop_injective L.axes v.1 (hx.symm.trans hi))
    rw [sum_eq_single_of_mem i (mem_univ i) hz,if_pos hi]
    exact L.bit _ _ _ _ _
  · push Not at hp
    simp [hp]

def graph : SimpleGraph (Spot X l) where
  Adj x y := L.matrix x y = 1
  symm := by
    constructor
    intro x y h
    exact (L.symmetric_matrix y x).trans h
  loopless := by
    constructor
    rintro ⟨x,v⟩
    rw [L.self,L.zero]
    exact zero_ne_one

theorem adj [DecidableRel L.graph.Adj] : L.matrix = L.graph.adjMatrix ℝ := by
  ext x y
  rw [SimpleGraph.adjMatrix_apply]
  split
  · exact ‹L.graph.Adj x y›
  · exact (L.binary_matrix x y).resolve_right ‹¬ L.graph.Adj x y›

end Layout

end A57.Spin
end
