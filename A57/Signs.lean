import A57.Signs.Conclusions

/-!
# Symmetry and a necessary condition on the order

For a connected graph of average rank two with at least eleven vertices
the automorphism group is an elementary abelian 2-group acting freely.
This holds for simple and repeated adjacency spectra alike. With two
states the class sizes are divisible by four. Consequently the order
of a repeated-spectrum example in this range is divisible by four.
-/
set_option autoImplicit false
noncomputable section
namespace A57
open Finset SpectralMixing A57.Order
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (hc : G.Connected) (hr : (timeAverage G).rank = 2) (hn : 11 ≤ Fintype.card V)
include hc hr hn

theorem free_symmetry :
    (∀ e : symmetries G, e^2 = 1) ∧
    (∀ e f : symmetries G, e*f = f*e) ∧
    (∀ (e : symmetries G) (v : V), e.val v = v → e = 1) ∧
    (∀ (e : symmetries G) (v : V), (timeAverage G).row (e.val v) = (timeAverage G).row v) := by
  rcases le_or_gt (univ.image (timeAverage G).row).card 2 with h|h
  · exact (Signs.two hc hr hn h).1
  · exact Order.free_action hc hr h

theorem symmetry_order :
    (∃ d : ℕ, Nat.card (symmetries G) = 2^d) ∧
    ∀ v, Nat.card (symmetries G) ∣
      (univ.filter fun u => (timeAverage G).row u = (timeAverage G).row v).card := by
  obtain ⟨h,_,h₁,h₂⟩ := free_symmetry hc hr hn
  constructor
  · exact (IsPGroup.iff_card (p := 2)).mp (fun e => ⟨1,by simpa using h e⟩)
  · intro v
    refine divides_of_free h₁ _ fun e u hu => ?_
    exact mem_filter.mpr ⟨mem_univ _,(h₂ e u).trans (mem_filter.mp hu).2⟩

theorem two_state_order (ht : (univ.image (timeAverage G).row).card = 2) :
    4 ∣ Fintype.card V ∧ ∀ v,
      4 ∣ (univ.filter fun u => (timeAverage G).row u = (timeAverage G).row v).card :=
  (Signs.two hc hr hn ht.le).2

theorem repeated_order (ht : ¬(G.adjMatrix ℝ).charpoly.roots.Nodup) :
    4 ∣ Fintype.card V ∧ ∀ v,
      4 ∣ (univ.filter fun u => (timeAverage G).row u = (timeAverage G).row v).card :=
  (Signs.two hc hr hn (Signs.repeated hc hr ht)).2

end A57
end
