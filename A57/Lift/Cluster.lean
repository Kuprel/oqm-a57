import A57.Lift.Line
import A57.Lift.Disjoint

/-!
# All but one column agree up to a unit modulo two
-/
set_option autoImplicit false
noncomputable section
namespace A57.Lift
open Finset Matrix
open scoped Classical

open SpectralMixing IsLocalRing A57.Parity
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {R : ValuationSubring ℝ} {D : Modes (G.adjMatrix ℝ)}

variable [CharP (ResidueField R) 2] (T : Chart R D) {i j k l : V}

theorem cluster (hr : D.mixing.rank = 2) (ho : Odd (Fintype.card V))
    (hn : 4 ≤ Fintype.card V) :
    ∃ e, ∀ i j, i ≠ e → j ≠ e → Linked (T.q.col i) (T.q.col j) := by
  let L := fun i j => Linked (T.q.col i) (T.q.col j)
  have test {i j k l} (ha : ¬ L i j)
      (hik : k ≠ i) (hil : l ≠ i) (hjk : k ≠ j) (hjl : l ≠ j) : L k l := by
    apply (alternatives T hr k l).resolve_right
    exact disjoint T ho hik.symm hil.symm hjk.symm hjl.symm
      ((alternatives T hr i j).resolve_left ha)
  by_cases h : ∀ i j, L i j
  · obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
    exact ⟨v,fun i j _ _ => h i j⟩
  push Not at h
  obtain ⟨a,b,h⟩ := h
  have hh : ({a,b}ᶜ : Finset V).card > 1 := by
    rw [card_compl]
    have hs : ({a,b} : Finset V).card ≤ 2 := card_le_two
    omega
  obtain ⟨k,hk,l,hl,hkl⟩ := one_lt_card.mp hh
  simp only [mem_compl,mem_insert,mem_singleton,not_or] at hk hl
  by_cases he : L k a
  · have link' (i) (hi : i ≠ b) : Linked (T.q.col k) (T.q.col i) := by
      by_cases hn' : i = a
      · exact hn'.symm ▸ he
      exact test h hk.1 hn' hk.2 hi
    exact ⟨b,fun i j hi hj => (link' i hi).symm.trans (link' j hj)⟩
  have he' := test he hkl.symm (Ne.symm hk.2) hl.1 (show b ≠ a by
    intro he
    exact h (he ▸ Linked.refl (T.q.col a)))
  have link' (i) (hi : i ≠ a) : Linked (T.q.col l) (T.q.col i) := by
    by_cases hn' : i = b
    · exact hn'.symm ▸ he'
    exact test h hl.1 hi hl.2 hn'
  exact ⟨a,fun i j hi hj => (link' i hi).symm.trans (link' j hj)⟩

end A57.Lift
end
