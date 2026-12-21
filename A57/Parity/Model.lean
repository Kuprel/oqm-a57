import A57.Parity.Factors
import A57.Parity.Walks

/-!
# Residue data that retain the rank bound
-/
set_option autoImplicit false
noncomputable section
namespace A57.Parity
open Finset Matrix
open scoped Classical

open SpectralMixing IsLocalRing Polynomial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {K : Type*} [Field K]

structure Model (G : SimpleGraph V) [DecidableRel G.Adj] (K : Type*) [Field K] where
  z : V → K
  Q : Matrix V V K
  nonzero : ∀ i, Q.col i ≠ 0
  perp : ∀ {i j}, i ≠ j → Q.col i ⬝ᵥ Q.col j = 0
  eigen : ∀ i, (G.adjMatrix K).mulVec (Q.col i) = z i • Q.col i
  factors : (G.adjMatrix K).charpoly = ∏ i, (X - C (z i))
  trace_zero : ∑ i, z i = 0
  square : ∀ i, ∃ j, z j = z i ^ 2
  bound : ∀ {J : Type} [Fintype J] (k : J → ℕ), (joint G Q k).rank ≤ (timeAverage G).rank

theorem model (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ (K : Type) (_ : Field K), CharP K 2 ∧ Nonempty (Model G K) := by
  obtain ⟨R,hR⟩ := place
  obtain ⟨T⟩ := charts R (modes (adjacency_hermitian G))
  refine ⟨ResidueField R,inferInstance,hR,⟨T.root,T.vector,T.vector_ne,T.perp,T.eigen,
    T.factors,T.zero_trace,T.square_occurs,?_⟩⟩
  exact fun k => T.rank_joint k

namespace Model
open Module Submodule
variable (M : Model G K)

/-- The actual vectors can coalesce, while different roots still give
linearly independent vectors. The space includes the constant vector. -/
def space := span K (Set.range (joint G M.Q (fun _ : Unit => 0)).col)

theorem dim_le : finrank K M.space ≤ (timeAverage G).rank := by
  have h := M.bound (fun _ : Unit => 0)
  rw [rank_eq_finrank_span_cols] at h
  exact h

theorem col_mem (i : V) : M.Q.col i ∈ M.space :=
  subset_span ⟨Sum.inl i,rfl⟩

theorem one_mem : 1 ∈ M.space := by
  apply subset_span
  refine ⟨Sum.inr (),?_⟩
  change (G.adjMatrix K ^ 0).mulVec 1 = _
  rw [pow_zero,one_mulVec]

theorem direction (i : V) :
    Module.End.HasEigenvector (G.adjMatrix K).mulVecLin (M.z i) (M.Q.col i) :=
  ⟨Module.End.mem_eigenspace_iff.mpr (M.eigen i),M.nonzero i⟩

theorem root_bound : (univ.image M.z).card ≤ (timeAverage G).rank := by
  let s := univ.image M.z
  have hi (x : s) : ∃ i, M.z i = x.val := by
    obtain ⟨i,_,he⟩ := mem_image.mp x.property
    exact ⟨i,he⟩
  choose f hf using hi
  have ha := Module.End.eigenvectors_linearIndependent' (G.adjMatrix K).mulVecLin
    (fun x : s => x.val) Subtype.val_injective (fun x => M.Q.col (f x)) fun x => by
      rw [← hf]
      exact M.direction _
  have hs : span K (Set.range (fun x : s => M.Q.col (f x))) ≤ M.space := by
    apply span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact M.col_mem _
  have hh := (finrank_mono hs).trans M.dim_le
  rw [finrank_span_eq_card ha,Fintype.card_coe] at hh
  exact hh

end Model

end A57.Parity
end
