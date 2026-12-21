import A57.Peak.Cluster
import A57.Peak.Quotient
import A57.Peak.Divides

/-!
# No singleton when the degree bound is attained by at least three states
-/
set_option autoImplicit false
noncomputable section
namespace A57.Peak
open Finset Matrix
open scoped Classical

open A57.Order A57.Order.RootCode
variable {V : Type*} [Fintype V] [DecidableEq V] {C : RootCode V} {z : V → ℝ}
  (h : C.Keep z)

variable {h}
namespace Hole
variable (H : Hole h)


theorem common {l k : Level h} (hl : l ≠ H.t) (hk : k ≠ H.t) :
    weight h k ∣ ∑ t ∈ H.cluster l, weight h t := by
  obtain ⟨d,hd⟩ := H.distribution l hl
  have hc := (Nat.coprime_two_right.mpr (H.odd_weight k hk)).pow_right d
  exact hc.dvd_of_dvd_mul_left (hd ▸ H.divides k hk)

theorem one (l : Level h) (hl : l ≠ H.t) :
    ∑ t ∈ H.cluster l, weight h t = weight h l := by
  have hn (x : Level h) (hx : x ∈ H.cluster l) := ((H.in_cluster l x).mp hx).1
  refine unique_of_spaced _ _ (H.spaced l hl) ?_ (fun x hx => H.common hl (hn x hx))
    l (H.self l hl)
  intro x hx
  have := H.large x (hn x hx)
  unfold weight
  omega

theorem same_size {l k : Level h} (hl : l ≠ H.t) (hk : k ≠ H.t) : l = k := by
  have he := H.common hl hk
  have hf := H.common hk hl
  rw [H.one l hl] at he
  rw [H.one k hk] at hf
  have ha := Nat.dvd_antisymm he hf
  have := H.large l hl
  have := H.large k hk
  apply H.inj
  unfold weight at ha
  omega

include H in
theorem few : (allLevels h).card ≤ 2 := by
  by_contra! hlt
  have ht : 1 < (univ : Finset (Level h)).card := by
    rw [card_univ,Fintype.card_coe]; omega
  obtain ⟨l,_,hl⟩ := exists_mem_ne ht H.t
  have hs : (univ : Finset (Level h)) ⊆ {H.t,l} := by
    intro k _
    by_cases hk : k = H.t
    · simp [hk]
    · exact mem_insert_of_mem (mem_singleton.mpr (H.same_size hk hl))
  have hle := (card_le_card hs).trans card_le_two
  rw [card_univ,Fintype.card_coe] at hle
  omega

end Hole
variable (h)

theorem even_level {i : V} (hi : Hits h i) (hs : 2 < (allLevels h).card)
    (hn : (allLevels h).card < Fintype.card V) (l : Level h) : Even (size h l) := by
  obtain ⟨j,hj⟩ := more h hi hn
  by_contra ho
  exact hs.not_ge (Hole.few ⟨i,hi,j,hj,l,singleton h hi l ho⟩)

end A57.Peak
end
