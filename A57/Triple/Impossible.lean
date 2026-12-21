import A57.Triple.Budget
import A57.Triple.Hidden

/-!
# The contradiction at every odd order from eleven onward
-/
set_option autoImplicit false
noncomputable section
namespace A57.Triple
open Finset Matrix
open scoped Classical

open SpectralMixing A57.Order A57.Order.RootCode A57.Peak
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace Frame
variable (D : Frame G) {i j k : V}

include D in
theorem impossible (hn : 11 ≤ Fintype.card V) : False := by
  obtain ⟨f,hf⟩ := D.modes.connected_column D.conn
  obtain ⟨l,hl,hb⟩ := D.balance hf
  by_cases hc : D.cover (D.pairs f)
  · have h1 := D.lower (f := f) (Subset.refl _) hc
    have h2 := margin (k := (D.pairs f).card) (l := l) hn (by
      have := D.short f
      omega)
    linarith
  obtain ⟨ho,i,hi,a,ha⟩ := D.exceptional hf hc
  let s := (D.pairs f).erase i
  have hsub : s ⊆ D.pairs f := erase_subset i _
  have ht := D.thirteen hf hsub ha
  have hs : (D.pairs f).card = s.card + 1 := (card_erase_add_one hi).symm
  have h1 := D.lower hsub (D.hidden_cover ha)
  have h2 := exceptional_margin (k := s.card) (l := l) hn (by omega) ht
  have h3 : 4 ≤ D.bill i := D.charge (D.free hi)
  have h4 : ∑ j ∈ s, D.bill j + D.bill i = ∑ j ∈ D.pairs f, D.bill j :=
    sum_erase_add _ _ hi
  linarith

end Frame

end A57.Triple
end
