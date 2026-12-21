import A57.Parity
import A57.Signs

/-!
# The integer eigenvalues of any odd-order rank-two graph have one parity with at most one exception
-/
set_option autoImplicit false
noncomputable section
namespace A57.Triple
open Finset Matrix
open scoped Classical

open SpectralMixing A57.Order A57.Order.RootCode
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

open A57.Parity A57.Signs IsLocalRing

theorem residues {K : Type*} [Field K] [CharP K 2] (M : Model G K)
    (hr : (timeAverage G).rank ≤ 2) (ho : Odd (Fintype.card V)) :
    ∃ x : V, ∀ i j, i ≠ x → j ≠ x → M.z i = M.z j := by
  by_cases h : ∀ i j, M.z i = M.z j
  · obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by rw [Nat.odd_iff] at ho; omega)
    exact ⟨x,fun i j _ _ => h i j⟩
  push Not at h
  obtain ⟨a,b,hab⟩ := h
  have aux {i j : V} (hne : M.z i ≠ M.z j) (hi : M.Q.col i ⬝ᵥ M.Q.col i ≠ 0) :
      ∀ k, k ≠ i → M.z k = M.z j := by
    intro k hk
    exact (M.only hr hne k).resolve_left (fun he => hk (M.unique hr hne hi k he))
  rcases M.one_direction hr ho hab with h|h
  · exact ⟨a,fun i j hi hj => (aux hab h i hi).trans (aux hab h j hj).symm⟩
  · exact ⟨b,fun i j hi hj => (aux hab.symm h i hi).trans (aux hab.symm h j hj).symm⟩

theorem parity (D : Modes (G.adjMatrix ℝ)) (hr : (timeAverage G).rank ≤ 2)
    (ho : Odd (Fintype.card V)) :
    ∃ x : V, ∀ i j, i ≠ x → j ≠ x → ∀ a b : ℤ,
      D.energy i = a → D.energy j = b → Even (a-b) := by
  obtain ⟨R,hR⟩ := place
  obtain ⟨T⟩ := charts R D
  let M : Model G (ResidueField R) := ⟨T.root,T.vector,T.vector_ne,T.perp,T.eigen,
    T.factors,T.zero_trace,T.square_occurs,fun k => T.rank_joint k⟩
  have he (i : V) (a : ℤ) (ha : D.energy i = a) : M.z i = a := by
    have hh : T.value i = a := R.subtype_injective (by rw [T.value_spec,ha,map_intCast])
    change residue R (T.value i) = _
    rw [hh,map_intCast]
  obtain ⟨x,hx⟩ := residues M hr ho
  refine ⟨x,fun i j hi hj a b ha hb => ?_⟩
  have hh := hx i j hi hj
  rw [he _ _ ha,he _ _ hb,← sub_eq_zero,← Int.cast_sub,CharP.intCast_eq_zero_iff _ 2] at hh
  exact even_iff_two_dvd.mpr (by simpa using hh)

theorem unique_cost (D : Modes (G.adjMatrix ℝ)) (hr : (timeAverage G).rank ≤ 2)
    (ho : Odd (Fintype.card V)) (hi : Function.Injective D.energy) :
    ∃ x : V, ∀ i j, i ≠ x → j ≠ x → whole (D.energy i) → whole (D.energy j) →
      cost (D.energy i) = cost (D.energy j) → i = j := by
  obtain ⟨x,hx⟩ := parity D hr ho
  refine ⟨x,?_⟩
  rintro i j hin hjn ⟨a,ha⟩ ⟨b,hb⟩ he
  rw [ha,hb] at he
  apply hi
  rw [ha,hb,same_value he (hx i j hin hjn a b ha hb)]

end A57.Triple
end
