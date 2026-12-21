import A57.Signs.LocalBound

/-!
# Removing the choice of split basis and sign patterns

The positive column exists by connectedness. The hypotheses in the
result refer only to the graph and the actual time average.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Signs
open Matrix Finset SpectralMixing A57.Order
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : Modes (G.adjMatrix ℝ)}

def Free (G : SimpleGraph V) [DecidableRel G.Adj] :=
    (∀ e : symmetries G, e^2 = 1) ∧
    (∀ e f : symmetries G, e*f = f*e) ∧
    (∀ (e : symmetries G) (v : V), e.val v = v → e = 1) ∧
    (∀ (e : symmetries G) (v : V), (timeAverage G).row (e.val v) = (timeAverage G).row v)

def Four (G : SimpleGraph V) [DecidableRel G.Adj] :=
    (4 ∣ Fintype.card V) ∧
    ∀ v, 4 ∣ (univ.filter fun u => (timeAverage G).row u = (timeAverage G).row v).card

theorem actual (D : Modes (G.adjMatrix ℝ)) : timeAverage G = D.mixing :=
  timeAverage_modes G D

namespace Sides
variable (S : Sides D) {i j : V}

theorem Patterns.free {S : Sides D} (P : S.Patterns i j) : Free G := by
  let E := fun e : symmetries G => S.action P.first e
  refine ⟨fun e => (E e).involution,fun e f => (E e).commute (E f),
    fun e _ h => (E e).free P h,fun e v => ?_⟩
  rw [actual D]
  exact (S.same _ _).mp ((E e).preserves v)

theorem Patterns.four {S : Sides D} (P : S.Patterns i j) : Four G := by
  constructor
  · have eq : (S.level true).card + (S.level false).card = Fintype.card V := by
      have h := card_filter_add_card_filter_not (s := univ) (fun u => S.side u = true)
      simpa [level] using h
    rw [← eq]
    exact dvd_add (P.divisible _) (P.divisible _)
  · intro v
    rw [actual D]
    simp only [← S.same]
    exact P.divisible _

end Sides

theorem two (hc : G.Connected) (hr : (timeAverage G).rank = 2)
    (hn : 11 ≤ Fintype.card V) (ht : (univ.image (timeAverage G).row).card ≤ 2) :
    Free G ∧ Four G := by
  let _ := hc.nonempty
  rw [timeAverage_eq] at hr
  obtain ⟨D,hs,hd⟩ := (modes (adjacency_hermitian G)).exists_split hr
  rw [actual D] at ht
  obtain ⟨S⟩ := sides hs hd ht
  obtain ⟨i,j,P⟩ := S.patterns hc hn
  exact ⟨P.free,P.four⟩

theorem repeated (hc : G.Connected) (hr : (timeAverage G).rank = 2)
    (ht : ¬(G.adjMatrix ℝ).charpoly.roots.Nodup) :
    (univ.image (timeAverage G).row).card ≤ 2 := by
  let _ := hc.nonempty
  rw [timeAverage_eq] at hr
  obtain ⟨D,hs,hd⟩ := (modes (adjacency_hermitian G)).exists_split hr
  have hrep : ¬ Function.Injective D.energy := by
    intro h
    apply ht
    rw [D.roots_modes,Multiset.nodup_map_iff_inj_on univ.nodup]
    exact h.injOn
  obtain ⟨a,b,_,h⟩ := (D.repeated_iff hrep).mp hd
  rw [actual D]
  refine (card_le_card (t := {D.mixing.row a,D.mixing.row b}) ?_).trans card_le_two
  intro x hx
  obtain ⟨u,_,rfl⟩ := mem_image.mp hx
  simp only [mem_insert,mem_singleton]
  exact (h u).imp (fun hu => (state_iff hs _ _).mpr ((hs.row_eq _ _).mp hu))
    (fun hu => (state_iff hs _ _).mpr ((hs.row_eq _ _).mp hu))

end A57.Signs
end
