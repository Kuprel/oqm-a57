import A57.Spin.Readout
import A57.Spin.Carrier

/-!
# The binary tile for a selected local column
-/
set_option autoImplicit false
noncomputable section
namespace A57.Spin
open Finset Matrix
open scoped Classical

open A57.Witness A57.Witness.Word A57.Witness.Double A57.Witness.Many
variable {t g l : ℕ}

namespace ArrayData
variable (A : ArrayData t g)

def cell (j : Port t) (k : Local A.G j) : A.G.Node {j.1} :=
  A.G.cut {j.1} (Function.update A.G.unit j.1 k)

theorem cut_eq (j : Port t) (x y : A.G.Label) :
    A.G.cut {j.1} x = A.G.cut {j.1} y ↔ x j.1 = y j.1 := by
  constructor
  · intro h
    exact congrFun h ⟨j.1,mem_singleton_self _⟩
  · intro h
    funext ⟨i,hi⟩
    obtain rfl := mem_singleton.mp hi
    exact h

theorem cell_eq (j : Port t) (k : Local A.G j) (x : A.G.Label) :
    A.cell j k = A.G.cut {j.1} x ↔ k = x j.1 := by
  simp only [cell,A.cut_eq,Function.update_self]

def weight (j : Port t) (k : Local A.G j) (x : A.G.Label) : ℤ :=
  A.factor j * ((if (A.page j).center = x j.1 then 1 else 0) - (if k = x j.1 then 1 else 0))

theorem on_cell (j : Port t) (k : Local A.G j) (x : A.G.Label) :
    A.G.tileValue (A.cell j k) (-1) x = A.weight j k x := by
  simp only [Grid.tileValue,weight,factor,Grid.volume,prod_singleton,A.cell_eq,A.cut_eq,
    page,abs_neg,abs_one]
  by_cases h : A.G.unit j.1 = x j.1 <;> by_cases h' : k = x j.1 <;>
    simp only [h,h',↓reduceIte] <;> ring

variable [NeZero t]

theorem contact (j : Port t) (k : Local A.G j) :
    Acts A.G.matrix.standard (A.G.tile (A.cell j k) (-1)) (fun u => (A.weight j k u:ℝ)) := by
  intro x u
  rw [A.G.tile_action (singleton_nonempty _),A.on_cell]

def wire : A.Tag → A.G.Label → A.G.Label → ℝ
  | .inl _ => fun x y => if x = y then 1 else 0
  | .inr ⟨j,k,_⟩ => A.G.tile (A.cell j k) (-1)

def gain : A.Tag → A.G.Label → ℤ
  | .inl _ => fun _ => 1
  | .inr ⟨j,k,_⟩ => A.weight j k

omit [NeZero t] in
theorem wire_binary (r : A.Tag) (x y : A.G.Label) :
    A.wire r x y = 0 ∨ A.wire r x y = 1 := by
  rcases r with _|⟨j,k,_⟩
  · simp [wire]; tauto
  · exact A.G.tile_binary _ (by decide) _ _

omit [NeZero t] in
theorem wire_symm (r : A.Tag) (x y : A.G.Label) :
    A.wire r x y = A.wire r y x := by
  rcases r with _|⟨j,k,_⟩
  · simp [wire,eq_comm]
  · exact A.G.tile_symmetric _ _ _ _

theorem wire_acts (r : A.Tag) :
    Acts A.G.matrix.standard (A.wire r) (fun u => (A.gain r u:ℝ)) := by
  rcases r with _|⟨j,k,_⟩
  · intro x u
    simp [wire,gain,ite_mul]
  · exact A.contact _ _

end ArrayData

end A57.Spin
end
