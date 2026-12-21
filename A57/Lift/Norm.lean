import A57.Lift.Cluster
import A57.Lift.Energy

/-!
# All common columns have squared norm divisible by four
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

omit [CharP (ResidueField R) 2] in
theorem perp (h : i ≠ j) : (∑ u, T.q u i*T.q u j) = 0 := by
  apply R.subtype_injective
  simp only [map_sum,map_mul,map_zero,inner T h]

omit [CharP (ResidueField R) 2] in
theorem mass4 (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h : Linked (T.q.col i) (T.q.col j)) (h' : Linked (T.q.col i) (T.q.col k)) :
    (4:R) ∣ ∑ u, T.q u i ^ 2 := by
  obtain ⟨r,_,hr⟩ := h
  obtain ⟨s,_,hs⟩ := h'
  have hd : (4:R) ∣ ∑ u, (T.q u i - r*T.q u j)*(T.q u i - s*T.q u k) := by
    rw [show (4:R) = 2*2 by norm_num]
    exact Finset.dvd_sum fun u _ => mul_dvd_mul (hr u) (hs u)
  have hb (u) : (T.q u i - r*T.q u j)*(T.q u i - s*T.q u k) =
      T.q u i^2 - s*(T.q u i*T.q u k) - r*(T.q u i*T.q u j) +
        (r*s)*(T.q u j*T.q u k) := by ring
  simpa only [hb,sum_add_distrib,sum_sub_distrib,← mul_sum,perp T hij,perp T hik,perp T hjk,
    mul_zero,sub_zero,add_zero] using hd

def Grouped (T : Chart R D) (e : V) :=
  ∀ i j, i ≠ e → j ≠ e → Linked (T.q.col i) (T.q.col j)

omit [CharP (ResidueField R) 2] in
theorem Grouped.mass {T : Chart R D} {e : V} (H : Grouped T e) (hn : 4 ≤ Fintype.card V)
    (hi : i ≠ e) : (4:R) ∣ ∑ u, T.q u i^2 := by
  have hs : 1 < ({e,i}ᶜ : Finset V).card := by
    rw [card_compl]
    have hs : ({e,i} : Finset V).card ≤ 2 := card_le_two
    omega
  obtain ⟨j,hj,k,hk,hjk⟩ := one_lt_card.mp hs
  simp only [mem_compl,mem_insert,mem_singleton,not_or] at hj hk
  exact mass4 T (Ne.symm hj.2) (Ne.symm hk.2) hjk (H _ _ hi hj.1) (H _ _ hi hk.1)

end A57.Lift
end
