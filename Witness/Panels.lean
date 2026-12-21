import Witness.Crossings
import Witness.Powers

/-!
# The graph of five binary edge families
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset
namespace JointLift
variable {n b l t : ℕ}

open Matrix SpectralMixing Filter Topology
open scoped Classical
attribute [local simp] at_two at_three
variable {I : Type} [Fintype I] [DecidableEq I] {H : Hadamard I}

namespace Crossings
variable (A : Crossings H n) (D : Band H n)

def panel : Matrix Part Part (Band H n) :=
  !![D, Band.empty H n, A.a, A.b;
     Band.empty H n, D, A.c, A.d;
     A.a, A.c, D, Band.empty H n;
     A.b, A.d, Band.empty H n, D]

theorem symm (a b : Part) : A.panel D a b = A.panel D b a := by
  fin_cases a <;> fin_cases b <;> rfl

theorem diagonal (a : Part) : A.panel D a a = D := by
  fin_cases a <;> rfl

def spectrum (u : Word n × I) : Block := A.block u.1 u.2 (D.value u.1 u.2)

theorem evaluation (u : Word n × I) (a b : Part) :
    ((A.panel D a b).value u.1 u.2 : ℝ) = (A.spectrum D u).matrix a b := by
  have he : (Band.empty H n).value u.1 u.2 = 0 := by
    simp [Band.empty,Band.value,fourier]
  fin_cases a <;> fin_cases b <;> simp [panel,he,spectrum,block,Block.matrix]

def entry (x y : Base.Site n I) : ℝ :=
  (A.panel D x.2 y.2).raw (Word.add x.1.1 y.1.1) x.1.2 y.1.2

theorem symmetric (x y : Base.Site n I) : A.entry D x y = A.entry D y x := by
  rw [entry,entry,Word.comm,A.symm,Band.symmetric]

def graph (hz : ∀ i, D.raw (zero _) i i = 0) : SimpleGraph (Base.Site n I) where
  Adj x y := A.entry D x y = 1
  symm := by
    constructor
    intro x y h
    exact (A.symmetric D y x).trans h
  loopless := by
    constructor
    intro x
    simp [entry,A.diagonal,hz]

theorem adjacency (hz : ∀ i, D.raw (zero _) i i = 0) (x y : Base.Site n I) :
    (A.graph D hz).adjMatrix ℝ x y = A.entry D x y := by
  rw [SimpleGraph.adjMatrix_apply]
  split
  · exact (show A.entry D x y = 1 from ‹(A.graph D hz).Adj x y›).symm
  · exact (((A.panel D x.2 y.2).binary _ _ _).resolve_right
        ‹¬ (A.graph D hz).Adj x y›).symm

def resolve (hz : ∀ i, D.raw (zero _) i i = 0) (hg : ∀ u, (A.spectrum D u).Valid)
    (hu : Function.Injective fun u => (A.spectrum D u).key) :
    Resolution (A.graph D hz) where
  basis := H.standard.walsh n
  block := A.spectrum D
  good := hg
  unique := hu
  action x u a b := by
    simp only [A.adjacency,entry]
    rw [← A.evaluation D u a b]
    exact (A.panel D a b).eigen x u

theorem graph_four (hz : ∀ i, D.raw (zero _) i i = 0)
    (hg : ∀ u, (A.spectrum D u).Valid)
    (hu : Function.Injective fun u => (A.spectrum D u).key) :
    Four (Fintype.card I * 2^(n+2)) := by
  let G := A.graph D hz
  let h := (A.resolve D hz hg hu).proof (zero n,H.unit)
  refine ⟨Base.Site n I,inferInstance,inferInstance,?_,G,h.connected,h.simple_roots,h.quartic,?_⟩
  · simp only [Base.Site,Part,Fintype.card_prod,Word.card,Fintype.card_fin,pow_add]
    ring
  · rw [← walk_property]
    exact ⟨h.rank,h.state_count⟩

end Crossings

end JointLift
end A57.Witness
end
