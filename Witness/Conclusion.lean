import Witness.Graph
import Witness.FourTypes
import Witness.Example

/-!
# Consequences for the continuous-time walk

The same four affine coordinates work for all the modes. An interior
coordinate sees every eigenvalue, which forces connectedness.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness.Masks.Valid
open Matrix Finset SpectralMixing
attribute [local simp] at_two at_three
variable {m : Masks} (h : m.Valid) [DecidableRel h.graph.Adj]

def proof : FourTypes h.graph where
  data := h.data
  label := Prod.snd
  mark := mark
  section_mark _ := rfl
  simple := h.simple
  degree := h.degree
  profile := h.profile
  changes := h.changes

theorem rank : (timeAverage h.graph).rank = 2 := h.proof.rank

theorem states (x y : Vertex) :
    (timeAverage h.graph).row x = (timeAverage h.graph).row y ↔ x.2 = y.2 :=
  h.proof.states x y

theorem state_count : (univ.image (timeAverage h.graph).row).card = 4 := h.proof.state_count

theorem connected : h.graph.Connected := h.proof.connected

theorem simple_roots : (h.graph.adjMatrix ℝ).charpoly.roots.Nodup := h.proof.simple_roots

theorem quartic (r : ℝ) (hr : r ∈ (h.graph.adjMatrix ℝ).charpoly.roots) :
    (minpoly ℚ r).natDegree = 4 := h.proof.quartic r hr

/-- The vertex degrees are the row sums of the trivial Fourier block. -/
theorem valency (x : Vertex) :
    (h.graph.degree x : ℝ) = ∑ j, (m.spectrum (Word.zero 15)).matrix x.2 j := by
  have he : (h.graph.adjMatrix ℝ *ᵥ Function.const _ 1) x = (h.graph.degree x : ℝ) := by
    rw [SimpleGraph.adjMatrix_mulVec_const_apply,mul_one]
  rw [← he,← h.adjacency,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simpa only [Word.at_zero,Int.cast_one,mul_one,one_mul,Function.const_apply] using!
    m.system.shift x.1 (Word.zero 15) x.2 j

end A57.Witness.Masks.Valid

namespace A57.Witness
open Word

def first : ℕ → ℕ → ℕ
  | 0,z => z
  | n+1,z => first n (z % base n)

theorem unpack_first {n : ℕ} {f : Word n → ℤ} (h : InRange f) :
    (first n (pack f).toNat : ℤ) = f (Word.zero n) := by
  induction n with
  | zero => rw [first,pack,Word.zero,Int.toNat_of_nonneg (h _).1]
  | succ n ih =>
    rw [first,(split_pack h).1]
    exact ih (h.branch false)

theorem trivial_entry (u : ℕ) :
    fourier (binary u) (Word.zero 15) = (first 15 (fft 15 u) : ℤ) - 32768 := by
  have h := unpack_first (digits_range u (le_refl 15))
  rw [← fft_correct u (le_refl 15),Int.toNat_natCast,digits] at h
  omega

theorem Masks.trivial (m : Masks) :
    m.spectrum (Word.zero 15) =
      readBlock (first 15 m.transform.a) (first 15 m.transform.b) (first 15 m.transform.c)
        (first 15 m.transform.d) (first 15 m.transform.e) := by
  simp only [Masks.spectrum,trivial_entry,readBlock,Masks.transform]

end A57.Witness

namespace A57
open SpectralMixing Witness Matrix Finset Filter Topology
open scoped Classical

namespace Witness.Example

theorem valid : graphData.Valid := by
  obtain ⟨hg,hu⟩ := graphData.verify_sound tag verified
  exact ⟨by decide +kernel,hg,hu⟩

def graph : SimpleGraph Vertex := valid.graph

private theorem center :
    graphData.spectrum (Word.zero 15) = ⟨16402,16408,16390,16396,10923⟩ := by
  rw [graphData.trivial]
  have hc : (first 15 graphData.transform.a, first 15 graphData.transform.b,
      first 15 graphData.transform.c, first 15 graphData.transform.d,
      first 15 graphData.transform.e) = (49170,49176,49158,49164,43691) := by
    decide +kernel
  exact congrArg (fun x : ℕ × ℕ × ℕ × ℕ × ℕ =>
    readBlock x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) hc

theorem degrees (x : Vertex) : graph.degree x = ![43733,43709,43715,43727] x.2 := by
  apply Nat.cast_injective (R := ℝ)
  unfold graph
  rw [valid.valency,center,Fin.sum_univ_four]
  rcases x with ⟨x,i⟩
  fin_cases i <;> norm_num [Block.matrix,at_two,at_three]

theorem solution :
    graph.Connected ∧ (timeAverage graph).rank = 2 ∧
      (univ.image (timeAverage graph).row).card = 4 ∧
      (graph.adjMatrix ℝ).charpoly.roots.Nodup ∧
      ∀ r ∈ (graph.adjMatrix ℝ).charpoly.roots, (minpoly ℚ r).natDegree = 4 :=
  ⟨valid.connected,valid.rank,valid.state_count,valid.simple_roots,valid.quartic⟩

end Witness.Example

/-- The matrix in the statement is defined by the unitary walk itself.
Its four distinct rows are the four average states of the vertices. -/
theorem four_state_witness :
    Fintype.card Vertex = 131072 ∧
      ∃ G : SimpleGraph Vertex, G.Connected ∧
        (G.adjMatrix ℝ).charpoly.roots.Nodup ∧
        (∀ r ∈ (G.adjMatrix ℝ).charpoly.roots, (minpoly ℚ r).natDegree = 4) ∧
        ∃! M : Matrix Vertex Vertex ℝ, (∀ u v, Tendsto (fun T : ℝ =>
          (∫ t in 0..T, ‖NormedSpace.exp (((t : ℂ) * Complex.I) • G.adjMatrix ℂ) u v‖ ^ 2) / T)
          atTop (𝓝 (M u v))) ∧ M.rank = 2 ∧ (univ.image M.row).card = 4 := by
  obtain ⟨hc,hr,hs,hsimp,hdeg⟩ := Example.solution
  refine ⟨Witness.order,Example.graph,hc,hsimp,hdeg,?_⟩
  · rw [← walk_property]
    exact ⟨hr,hs⟩

end A57
end
