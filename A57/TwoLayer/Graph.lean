import A57.TwoLayer.Data

/-!
# The three integer edge tables
-/
set_option autoImplicit false
noncomputable section
namespace A57.TwoLayer
open Finset Matrix
open scoped Classical

open SpectralMixing A57.Witness A57.Witness.Word A57.Witness.Double
variable {X : Type} [Fintype X] [DecidableEq X]

namespace Board
variable (P : Board X)

abbrev Vertex (X : Type) := X × Side

def raw (x y : X) := triple (P.f x y) (P.g x y) (P.d x y)

def matrix : Matrix (Vertex X) (Vertex X) ℝ :=
  .of fun x y => P.raw x.1 y.1 x.2 y.2

def block (u : X) := triple (P.a u) (P.b u) (P.h u)

def modesAt (u : X) : Modes (P.block u) :=
  pairModes (2*P.a u+P.h u) (P.h u) (2*P.b u)

theorem acts (x u : X) (i j : Side) :
    (∑ y, P.matrix (x,i) (y,j)*P.F.basis.U y u) =
      P.F.basis.U x u * P.block u i j := by
  have hf := P.action.1 x u
  have hg := P.action.2.1 x u
  have hd := P.action.2.2 x u
  fin_cases i <;> fin_cases j <;>
    simp [matrix,raw,block,entries,add_mul,sum_add_distrib,hf,hg,hd,mul_add]

theorem zero_one (x y : Vertex X) : P.matrix x y = 0 ∨ P.matrix x y = 1 := by
  obtain ⟨ha,hb,hc⟩ := P.binary x.1 y.1
  have real {a : ℤ} (h : Bit a) : (a:ℝ) = 0 ∨ (a:ℝ) = 1 := by
    rcases h with rfl|rfl <;> simp
  have h := real hc
  rw [Int.cast_add] at h
  change P.raw x.1 y.1 x.2 y.2 = 0 ∨ P.raw x.1 y.1 x.2 y.2 = 1
  generalize x.2 = i
  generalize y.2 = j
  fin_cases i <;> fin_cases j <;> simp only [raw,entries] <;>
    first | exact real ha | exact real hb | exact h

theorem symmetric (x y : Vertex X) : P.matrix y x = P.matrix x y := by
  change P.raw y.1 x.1 y.2 x.2 = P.raw x.1 y.1 x.2 y.2
  generalize x.2 = i
  generalize y.2 = j
  fin_cases i <;> fin_cases j <;>
    simp [raw,entries,P.sym.1 y.1 x.1,P.sym.2.1 y.1 x.1,P.sym.2.2 y.1 x.1]

theorem diag (x : Vertex X) : P.matrix x x = 0 := by
  change P.raw x.1 x.1 x.2 x.2 = 0
  generalize x.2 = i
  fin_cases i <;> simp [raw,entries,(P.loop _).1,(P.loop _).2]

def graph : SimpleGraph (Vertex X) where
  Adj x y := P.matrix x y = 1
  symm := ⟨fun x y h => (P.symmetric x y).trans h⟩
  loopless := ⟨fun x h => zero_ne_one ((P.diag x).symm.trans h)⟩

theorem adjacency [DecidableRel P.graph.Adj] : P.matrix = P.graph.adjMatrix ℝ := by
  ext x y
  rw [SimpleGraph.adjMatrix_apply]
  split
  · exact ‹P.graph.Adj x y›
  · exact (P.zero_one x y).resolve_right ‹¬ P.graph.Adj x y›

end Board

end A57.TwoLayer
end
