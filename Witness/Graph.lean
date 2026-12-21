import Witness.Certificate
import Witness.Profiles
import Witness.Transform

/-!
# The actual graph

The five masks stand for the common internal connection set and the four
cross connections. The modes use the ordinary adjacency matrix of the
resulting finite simple graph.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Matrix Finset SpectralMixing
attribute [local simp] at_two at_three

abbrev Vertex := Word 15 × Part

theorem order : Fintype.card Vertex = 131072 := by
  simp only [Vertex,Part,Fintype.card_prod,Word.card,Fintype.card_fin]
  decide

namespace Masks
variable (m : Masks)

theorem scalar (z : ℕ) (u : Point) :
    (∑ x, (Word.char u x:ℝ) * (binary z x:ℝ)) = (Word.fourier (binary z) u : ℝ) := by
  simp [Word.fourier]

def system : Transform 15 Part where
  raw x := (m.atPoint x).matrix
  block u := (m.spectrum u).matrix
  modes u := (m.spectrum u).mode
  equation u i j := by
    fin_cases i <;> fin_cases j <;> simp [atPoint,spectrum,Block.matrix,scalar]

theorem values (x y : Vertex) : m.system.matrix x y = 0 ∨ m.system.matrix x y = 1 := by
  rcases x with ⟨x,i⟩
  rcases y with ⟨y,j⟩
  fin_cases i <;> fin_cases j <;>
    simp [Transform.matrix,system,Block.matrix,atPoint,bit_value]

theorem symmetric (x y : Vertex) : m.system.matrix y x = m.system.matrix x y := by
  rcases x with ⟨x,i⟩
  rcases y with ⟨y,j⟩
  change (m.atPoint (Word.add y x)).matrix j i = (m.atPoint (Word.add x y)).matrix i j
  rw [Word.comm y]
  have h := congrArg (fun M => M i j) (m.atPoint (Word.add x y)).hermitian.eq
  simpa using h

structure Valid : Prop where
  origin : binary m.e (Word.zero 15) = 0
  good : ∀ u, (m.spectrum u).Good
  unique : Function.Injective fun u => (m.spectrum u).key

variable {m}

namespace Valid
variable (h : m.Valid)

include h in
theorem diagonal (x : Vertex) : m.system.matrix x x = 0 := by
  rcases x with ⟨x,i⟩
  fin_cases i <;> simp [Transform.matrix,system,atPoint,Block.matrix,h.origin]

def graph (h : m.Valid) : SimpleGraph Vertex where
  Adj x y := m.system.matrix x y = 1
  symm := by
    constructor
    intro x y hx
    exact (m.symmetric x y).trans hx
  loopless := by
    constructor
    intro x
    rw [h.diagonal]
    exact zero_ne_one

theorem adjacency [DecidableRel h.graph.Adj] :
    m.system.matrix = h.graph.adjMatrix ℝ := by
  ext x y
  rw [SimpleGraph.adjMatrix_apply]
  split
  · exact ‹h.graph.Adj x y›
  · exact (m.values x y).resolve_right ‹¬h.graph.Adj x y›

def data [DecidableRel h.graph.Adj] : Modes (h.graph.adjMatrix ℝ) where
  Q := m.system.Q
  energy := m.system.energy
  cols := m.system.columns
  rows := m.system.lift.rows
  decomp := h.adjacency.symm.trans m.system.lift.decomp

variable [DecidableRel h.graph.Adj]

theorem energy (u : Point) (i : Part) :
    h.data.energy (u,i) = (m.spectrum u).mode.energy i := rfl

theorem simple : Function.Injective h.data.energy := by
  rintro ⟨u,i⟩ ⟨v,j⟩ he
  rw [h.energy,h.energy] at he
  have hp := ((m.spectrum u).minimal (h.good u).valid i).symm.trans
    ((congrArg (minpoly ℚ) he).trans ((m.spectrum v).minimal (h.good v).valid j))
  have huv := h.unique (Block.key_of_poly hp)
  subst v
  rw [(m.spectrum u).simple (h.good u).valid he]

theorem degree (w : Vertex) : (minpoly ℚ (h.data.energy w)).natDegree = 4 := by
  exact (m.spectrum w.1).degree (h.good _).valid w.2

theorem square (x : Vertex) (w : Vertex) :
    h.data.Q x w ^ 2 = Transform.scale 15 ^ 2 * (m.spectrum w.1).mode.Q x.2 w.2 ^ 2 :=
  m.system.entry_square x w

def mark (i : Part) : Vertex := (Word.zero 15,i)

theorem profile (x w : Vertex) :
    h.data.Q x w ^ 2 =
      (1-level x.2) * h.data.Q (mark 0) w ^ 2 + level x.2 * h.data.Q (mark 1) w ^ 2 := by
  rw [h.square,h.square,h.square,(m.spectrum w.1).profile (h.good _).valid x.2 w.2]
  simp only [mark]
  ring

theorem changes : ∃ w, h.data.Q (mark 0) w ^ 2 ≠ h.data.Q (mark 1) w ^ 2 := by
  let u := Word.zero 15
  obtain ⟨i,hi⟩ := (m.spectrum u).changes (h.good u).valid
  refine ⟨(u,i),?_⟩
  rw [h.square,h.square]
  exact fun he => hi (mul_left_cancel₀ (pow_ne_zero 2 (Transform.scale_ne _)) he)

end Valid
end Masks
end A57.Witness
end
