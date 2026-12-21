import Witness.Placement

/-!
# The graph construction with a prescribed Hadamard factor

Only the original blocks, their separation modulo p, and a count of
unused prefixes enter the hypotheses on the graph. The choice of all
displacements and the verification of all translated blocks are internal.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Finset Matrix Filter Topology Tiles
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {L b t : ℕ}

theorem Placement.exists_of_card (H : Hadamard I) (size : Fintype.card I ≤ 2^b)
    (U : Finset (Word t)) (room : Fintype.card I ≤ U.card + 1) (hz : Word.zero t ∉ U) :
    ∃ D : Placement H b t, Function.Injective D.code ∧ ∀ j, j ≠ H.unit → D.addr j ∈ U := by
  let V := insert (Word.zero t) U
  let z : ↥V := ⟨Word.zero t,mem_insert_self _ _⟩
  obtain ⟨e⟩ : Nonempty (I ↪ ↥V) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe,card_insert_of_notMem hz]; exact room)
  obtain ⟨c⟩ : Nonempty (I ↪ Word b) :=
    Function.Embedding.nonempty_of_card_le (by rw [Word.card]; exact size)
  let a := e.trans (Equiv.swap (e H.unit) z).toEmbedding
  let f := a.trans (Function.Embedding.subtype (· ∈ V))
  have e0 : f H.unit = Word.zero t := by
    change ((Equiv.swap (e H.unit) z) (e H.unit)).val = _
    rw [Equiv.swap_apply_left]
  have hn : ∀ j, j ≠ H.unit → f j ≠ Word.zero t :=
    fun j hj eq => hj (f.injective (eq.trans e0.symm))
  refine ⟨⟨c,f,hn⟩,c.injective,fun j hj => ?_⟩
  have hv : f j ∈ V := (a j).property
  exact (mem_insert.mp hv).resolve_left (hn j hj)

namespace Base

/-- Theorem H from the original spectral data and enough unused addresses.
The result includes the actual continuous-time limit. -/
theorem hadamard (H : Hadamard I) (size : Fintype.card I ≤ 2^b)
    (hL : 1 ≤ L) {p : ℤ} (scale : p ∣ (H.q : ℤ) * 2^L)
    (B : Base (width L b+t))
    (sep : Function.Injective fun u => (B.spectrum u).residue p)
    (U : Finset (Word t)) (room : Fintype.card I ≤ U.card + 1) (hz : Word.zero t ∉ U)
    (free : ∀ a ∈ U, ∀ x i, B.raw (Word.join a x) i i = 0) :
    Fintype.card (Site (width L b+t) I) = Fintype.card I * 2^(width L b+t+2) ∧
    ∃ G : SimpleGraph (Site (width L b+t) I), G.Connected ∧
    (G.adjMatrix ℝ).charpoly.roots.Nodup ∧
    (∀ r ∈ (G.adjMatrix ℝ).charpoly.roots, (minpoly ℚ r).natDegree = 4) ∧
    ∃! M : Matrix (Site (width L b+t) I) (Site (width L b+t) I) ℝ, (∀ u v, Tendsto (fun T : ℝ =>
      (∫ t in 0..T, ‖NormedSpace.exp (((t : ℂ) * Complex.I) • G.adjMatrix ℂ) u v‖ ^ 2)
        / T) atTop (𝓝 (M u v))) ∧ M.rank = 2 ∧ (univ.image M.row).card = 4 := by
  obtain ⟨D,hcD,hD⟩ := Placement.exists_of_card H size U room hz
  have hc := D.clear B (fun j hj => free _ (hD j hj))
  have h := B.multiplication (D.displacements L) hc sep (D.encoded hcD hL scale)
  exact ⟨h.1,B.graph (D.displacements L),h.2⟩

end Base
end A57.Witness
end
