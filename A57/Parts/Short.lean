import A57.Parts.Rectangular
import A57.Parts.Parabola
import A57.Parts.Nonintegral

/-!
# A shortage of neighbors and the state on the complement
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

structure Short (D : Modes (G.adjMatrix ℝ)) (X : Finset V) : Prop where
  split : D.Split
  rank : D.mixing.rank = 2
  conn : G.Connected
  order : 4 ≤ Fintype.card V
  independent : G.IsIndepSet X
  short : (near G X).card < X.card

namespace Short
variable {X : Finset V} (H : Short D X)
include H

theorem left : X.Nonempty :=
  card_pos.mp ((Nat.zero_le _).trans_lt H.short)

theorem positive (u) : 0 < G.degree u := by
  let _ := Fintype.one_lt_card_iff_nontrivial.mp (show 1 < Fintype.card V by
    have := H.order
    omega)
  exact H.conn.preconnected.degree_pos_of_nontrivial u

theorem across (hu : u ∈ X) (e : G.Adj u v) : v ∈ Xᶜ :=
  disjoint_near H.independent (reach hu e)

theorem right : Xᶜ.Nonempty := by
  obtain ⟨x,hx⟩ := H.left
  obtain ⟨v,hv⟩ := degree_pos_iff_nonempty.mp (H.positive x)
  exact ⟨v,H.across hx hv⟩

theorem gap : X.card = (near G X).card + 1 :=
  le_antisymm (deficit H.split H.rank H.right) H.short

theorem many : 2 ≤ X.card := by
  obtain ⟨x,hx⟩ := H.left
  obtain ⟨v,hv⟩ := degree_pos_iff_nonempty.mp (H.positive x)
  have hn := card_pos.mpr (show (near G X).Nonempty from ⟨v,reach hx hv⟩)
  rw [H.gap]
  omega

theorem same (hu : u ∈ Xᶜ) (hv : v ∈ Xᶜ) : D.feature.row u = D.feature.row v :=
  outside H.split H.rank H.short hu hv

theorem common (hu : u ∈ Xᶜ) (hv : v ∈ Xᶜ) : G.degree u = G.degree v :=
  by_contra fun h => D.degree_distinct h (H.same hu hv)

theorem identical (hu : u ∈ Xᶜ) (hv : v ∈ Xᶜ) (i) :
    D.Q u i ^ 2 = D.Q v i ^ 2 := by
  rw [← D.diag_entry,← D.diag_entry]
  exact congrFun (H.same hu hv) (i,i)

theorem visible (hu : u ∈ Xᶜ) (hi : D.energy i ≠ 0) : D.Q u i ≠ 0 := by
  intro hz
  have he (v) (hv : v ∈ Xᶜ) : D.Q v i = 0 :=
    sq_eq_zero_iff.mp (by rw [H.identical hv hu,hz]; norm_num)
  obtain ⟨v,hv⟩ := D.column_nonzero i
  have hm : v ∈ X := by_contra fun h => hv (he v (mem_compl.mpr h))
  apply mul_ne_zero hi hv
  rw [← eigen]
  exact sum_eq_zero fun y _ => by
    by_cases e : G.Adj v y
    · rw [if_pos e,he y (H.across hm e)]
    · rw [if_neg e]

end Short

end A57.Parts
end
