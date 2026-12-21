import A57.Hankel.States
import A57.Hankel.Connectivity

/-!
# A rational model with admissible moments gives a marked graph

The entries are integral and the two traces imply the exact binary
condition. The cross moment and the pivot columns give connectivity.
The rational segment gives the average states, including all ties.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Hankel
open Matrix Finset A57.Boundary SpectralMixing SpectralMixing.Layers.Exact
open scoped Classical
variable {V : Type*} [Fintype V] [LinearOrder V] {M : Mat V}

omit [LinearOrder V] in
theorem trace_squares (hs : Mᵀ = M) : (M*M).trace = ∑ i, ∑ j, M i j ^ 2 := by
  have h (i j : V) : M j i = M i j := congrArg (fun A => A i j) hs
  unfold Matrix.trace
  refine sum_congr rfl fun i _ => ?_
  rw [diag_apply,Matrix.mul_apply]
  exact sum_congr rfl fun j _ => by rw [h i j,sq]

namespace Model
variable {S : Space V} {X F : Mat V} {q : Bool → V} {w : Word V} {p : Pivots V}
  (D : Model S M q X F)
include D

theorem binary (h : S.Valid w p) (hi : integralMatrix M) (hs : Mᵀ = M) :
    (∀ i j, liftMatrix M i j = 0 ∨ liftMatrix M i j = 1) ∧ ∀ u, liftMatrix M u u = 0 := by
  apply force_binary
  · intro i j
    obtain ⟨z,hz⟩ := (whole_iff _).mp (hi i j)
    exact ⟨z,by simp [liftMatrix,hz]⟩
  · have hz : M.trace = 0 := (D.trace h.shift).symm.trans h.trace
    simpa [Matrix.trace,liftMatrix] using congrArg (Rat.castHom ℝ) hz
  · have he := h.second
    rw [D.square h.shift,D.sum,trace_squares hs] at he
    simpa [liftMatrix] using congrArg (Rat.castHom ℝ) he.symm

theorem realize (h : S.Valid w p) (hi : integralMatrix M) (hs : Mᵀ = M)
    (hl : Segment S F) : (liftMatrix M,q) ∈ marked (decode w) := by
  obtain ⟨hb,hd⟩ := D.binary h hi hs
  let G : SimpleGraph V := {
    Adj := fun i j => liftMatrix M i j = 1
    symm := ⟨fun i j hij => by
      have e : M j i = M i j := congrArg (fun A => A i j) hs
      simpa only [liftMatrix,Matrix.map_apply,e] using hij⟩
    loopless := ⟨fun i => by rw [hd]; exact zero_ne_one⟩ }
  have he : liftMatrix M = G.adjMatrix ℝ := by
    ext i j
    rw [SimpleGraph.adjMatrix_apply]
    split
    · exact ‹G.Adj i j›
    · exact (hb i j).resolve_right ‹¬G.Adj i j›
  exact ⟨D.record h,G,he.symm,D.connected h.shift he h.anchored h.linked,
    D.time_rank h.shift he hl,(D.mixing h.shift he).mp hl⟩

end Model
end A57.Hankel
end
