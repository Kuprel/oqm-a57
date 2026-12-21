import A57.Triple.Impossible

/-!
# At least four states at odd order from eleven onwards

These conclusions refer directly to the time average of the walk.
-/
set_option autoImplicit false
noncomputable section
namespace A57
open Finset Matrix SpectralMixing A57.Order
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (hc : G.Connected) (hr : (timeAverage G).rank = 2)
  (hn : 11 ≤ Fintype.card V) (ho : Odd (Fintype.card V))
include hc hr hn ho

theorem odd_states : 4 ≤ (univ.image (timeAverage G).row).card := by
  by_contra! h
  by_cases he : (univ.image (timeAverage G).row).card ≤ 2
  · have ht := (Signs.two hc hr hn he).2.1
    rw [Nat.odd_iff] at ho
    omega
  obtain ⟨D⟩ := Triple.frame hc hr ho (by omega)
  exact D.impossible hn

theorem odd_rigid : Nat.card (symmetries G) = 1 := by
  obtain ⟨⟨d,hd⟩,_⟩ := symmetry_order hc hr hn
  have hh := divides_of_free (free_symmetry hc hr hn).2.2.1 univ (fun _ _ _ => mem_univ _)
  rw [card_univ,hd] at hh
  rw [hd]
  cases d with
  | zero => simp
  | succ d =>
    have ht := dvd_trans (dvd_pow_self (2:ℕ) (Nat.succ_ne_zero d)) hh
    exact (Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr ht)).elim

theorem odd_constraints :
    4 ≤ (univ.image (timeAverage G).row).card ∧
    (G.adjMatrix ℝ).charpoly.roots.Nodup ∧ Nat.card (symmetries G) = 1 ∧
    (∀ r ∈ _root_.spectrum ℝ (G.adjMatrix ℝ),
      (minpoly ℚ r).natDegree < (univ.image (timeAverage G).row).card) ∧
    (let A := G.adjMatrix (ZMod 2)
     let n := Fintype.card V
     let d := A.mulVec 1
     (A.charpoly = Polynomial.X^n ∧ A.mulVec d = 0) ∨
     (A.charpoly = Polynomial.X * (Polynomial.X+1)^(n-1) ∧ A.mulVec d = d)) := by
  have hs := odd_states hc hr hn ho
  refine ⟨hs,?_,odd_rigid hc hr hn ho,fun _ he => odd_degree hc hr (by omega) ho he,
    odd_spectrum hc hr ho⟩
  by_contra hh
  have hl := Signs.repeated hc hr hh
  omega

end A57
end
