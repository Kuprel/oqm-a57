import A57.Parts.Complete

/-!
# Three vertices with the same open neighborhood
-/
set_option autoImplicit false
noncomputable section
namespace A57.Parts
open Finset Matrix
open scoped Classical

open SpectralMixing SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : Modes (G.adjMatrix ℝ)}
  {Y : Finset V} {i j u v : V}

namespace Short
variable {X : Finset V} (H : Short D X)
include H

theorem impossible : False := by
  obtain ⟨u,hu⟩ := H.left
  obtain ⟨v,hv⟩ := H.right
  have ht : 1 < (X.erase u).card := by
    rw [card_erase_of_mem hu,H.size]
    have := H.minimum
    omega
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp ht
  have eq : (G.adjMatrix ℝ).col a = (G.adjMatrix ℝ).col b := by
    funext x
    have eq : G.Adj x a ↔ G.Adj x b := by
      rw [adj_comm,← mem_neighborFinset,H.full (mem_erase.mp ha).2,
        adj_comm,← mem_neighborFinset,H.full (mem_erase.mp hb).2]
    simp [adjMatrix_apply,eq]
  let z : V → ℝ := Pi.single a (1:ℝ) - Pi.single b (1:ℝ)
  have hz : z ≠ 0 := by
    intro hz
    have hh := congrFun hz a
    simp [z,hab] at hh
  have hk : G.adjMatrix ℝ *ᵥ z = 0 := by
    unfold z
    rw [mulVec_sub,mulVec_single_one,mulVec_single_one,eq,sub_self]
  have zu : z u = 0 := by
    simp [z,Ne.symm (mem_erase.mp ha).1,Ne.symm (mem_erase.mp hb).1]
  have zv : z v = 0 := by
    have h : v ≠ a := by rintro rfl; exact mem_compl.mp hv (mem_erase.mp ha).2
    have h' : v ≠ b := by rintro rfl; exact mem_compl.mp hv (mem_erase.mp hb).2
    simp [z,h,h']
  obtain ⟨i,_,he⟩ := select H.split hz hk
  exact D.degree_distinct (H.different hu hv).ne (coincide H.rank (he u zu) (he v zv))

end Short

end A57.Parts
end
