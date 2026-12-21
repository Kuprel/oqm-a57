import A57.Lift.Content
import A57.Lift.Four
import A57.Lift.Pull
import A57.Parts

/-!
# A coefficient test at odd orders

The test uses four shifts and only integer arithmetic. Every coefficient
must vanish modulo a large power of two for at least one of eight choices.
-/
set_option autoImplicit false
namespace A57
open SpectralMixing Finset Matrix IsLocalRing Parity Lift
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

theorem odd_lift (hc : G.Connected) (hr : (timeAverage G).rank = 2)
    (ho : Odd (Fintype.card V)) (hn : 4 ≤ Fintype.card V) :
    ∃ a b c : ℕ, a < 2 ∧ b < 2 ∧ c < 2 ∧ ∀ j : ℕ,
      (2:ℤ)^(4*(Fintype.card V-1)) ∣
        (Lift.test (G.adjMatrix ℤ).charpoly a b c).coeff j := by
  let D := modes (adjacency_hermitian G)
  have hs := odd_simple hc hr ho
  rw [D.roots_modes,Multiset.nodup_map_iff_inj_on univ.nodup] at hs
  have hi : Function.Injective D.energy := fun _ _ h => hs _ (mem_univ _) _ (mem_univ _) h
  rw [Signs.actual D] at hr
  obtain ⟨R,hR⟩ := place
  obtain ⟨T⟩ := charts R D
  obtain ⟨e,a,b,c,ha,hb,hc',_,h⟩ := common T hr hi ho hn
  exact ⟨a,b,c,ha,hb,hc',pull (four fun r s h₁ h₂ => content T (h r s h₁ h₂))⟩

end A57
