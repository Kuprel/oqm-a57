import A57.Triple.Pairs

/-!
# All pairs share a cut, with at most one exceptional pair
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

open Signs
variable {a t : D.L} {f : V}

def cover (s : Finset V) : Prop := ∃ t : D.L, ∀ i ∈ s, D.cut i t

theorem locate (hc : D.cut i t) (hn : a ≠ t) {l : D.L} (hw : D.wedge i a l ≠ 0) :
    l = t := by
  obtain ⟨c,hc⟩ := hc
  by_contra hl
  apply hw
  rw [wedge,hc a hn,hc l hl]
  ring

theorem extends_cut (ha : ¬Even (size D.h a)) (hw : D.wedge i a t ≠ 0)
    (hn : D.code.block j ≠ D.code.block i) : D.cut j t := by
  by_cases h : D.amp j a = 0
  · exact D.hidden h fun e => hw (e ▸ D.wedge_self i a)
  exact D.align hn ha h hw

theorem both (ha : ¬Even (size D.h a)) (hi : i ∈ D.pairs f) (hj : j ∈ D.pairs f)
    (hne : i ≠ j) (he : D.amp i a ≠ 0) (hf : D.amp j a ≠ 0) :
    D.cover (D.pairs f) := by
  obtain ⟨u,hu⟩ := D.turn (D.free hi) he
  obtain ⟨v,hv⟩ := D.turn (D.free hj) hf
  have hneq := D.different hi hj hne
  have hau : a ≠ u := fun e => hu (e ▸ D.wedge_self i a)
  have hu' := D.locate (D.extends_cut ha hu hneq.symm) hau hv
  subst v
  refine ⟨u,fun k hk => ?_⟩
  by_cases h : k = i
  · rw [h]
    exact D.extends_cut ha hv hneq
  exact D.extends_cut ha hu (D.different hk hi h)

theorem positive_seen (hp : Positive D.modes f) (l : D.L) : D.amp f l ≠ 0 :=
  (mul_ne_zero_iff.mp (hp (pick D.h l) (pick D.h l)).ne').1

theorem exceptional (hp : Positive D.modes f) (hn : ¬D.cover (D.pairs f)) :
    (D.orbit f).card = 1 ∧
    ∃ i ∈ D.pairs f, ∃ a : D.L, ∀ j ∈ (D.pairs f).erase i, D.amp j a = 0 := by
  obtain ⟨a,ha⟩ := D.odd_level
  constructor
  · have hw : whole (D.z f) := by
      by_contra h
      obtain ⟨u,hu⟩ := D.turn h (D.positive_seen hp a)
      exact hn ⟨u,fun j hj => D.extends_cut ha hu (D.pair_iff.mp hj).1⟩
    obtain ⟨n,he⟩ := hw
    have hf : D.orbit f = {f} := by
      ext i
      rw [mem_singleton]
      exact ⟨fun hi => D.transfer hi he,fun e => e ▸ D.refl f⟩
    rw [hf,card_singleton]
  have hx : ∃ t : D.L, t ≠ a := by
    obtain ⟨x,_,he⟩ := exists_mem_ne
      (show 1 < (univ : Finset D.L).card by rw [card_univ,D.count]; decide) a
    exact ⟨x,he⟩
  obtain ⟨t,ht⟩ := hx
  have hv : ∃ i ∈ D.pairs f, D.amp i a ≠ 0 := by
    by_contra! h
    exact hn ⟨t,fun j hj => D.hidden (h j hj) ht.symm⟩
  obtain ⟨i,hi,he⟩ := hv
  refine ⟨i,hi,a,fun j hj => ?_⟩
  obtain ⟨hne,hj⟩ := mem_erase.mp hj
  by_contra hh
  exact hn (D.both ha hi hj hne.symm he hh)

theorem hidden_cover {s : Finset V} (hh : ∀ i ∈ s, D.amp i a = 0) :
    D.cover s := by
  obtain ⟨t,_,he⟩ := exists_mem_ne
    (show 1 < (univ : Finset D.L).card by rw [card_univ,D.count]; decide) a
  exact ⟨t,fun i hi => D.hidden (hh i hi) he.symm⟩

end Frame

end A57.Triple
end
