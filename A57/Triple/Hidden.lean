import A57.Triple.Patterns
import A57.Triple.Product

/-!
# Two concealed pairs require at least thirteen vertices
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

variable {a b c : D.L}

theorem unequal (hi : ¬whole (D.z i)) (ha : D.amp i a = 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : size D.h b ≠ size D.h c := by
  intro he
  have h1 := D.half hi (D.hidden ha hab)
  have h2 := D.half hi (D.hidden ha hac)
  rw [he] at h1
  have hp : 0 < (size D.h c:ℝ) := by exact_mod_cast pos D.h c
  have heq := mul_left_cancel₀ (by positivity : (2:ℝ) * (size D.h c:ℝ) ≠ 0)
    (h2.trans h1.symm)
  have hn := D.nonzero hi (D.hidden ha hab)
  have hw (u : V) : whole (D.Q u i / D.amp i b) := by
    rw [D.decode i u]
    rcases D.triple hab hac hbc (index D.h u) with e|e|e
    · exact ⟨0,by rw [e,ha,mul_zero,zero_div,Int.cast_zero]⟩
    · exact ⟨D.sg i u,by rw [e,mul_div_cancel_right₀ _ hn]⟩
    · rw [e]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with g|g
      · exact ⟨D.sg i u,by rw [g,mul_div_cancel_right₀ _ hn]⟩
      · exact ⟨-D.sg i u,by rw [g,mul_neg,neg_div,mul_div_cancel_right₀ _ hn,Int.cast_neg]⟩
  have ht := integral_adj G (pick D.h b) hw
  have hq : (∑ u, G.adjMatrix ℝ u (pick D.h b) * D.Q u i) = D.z i * D.amp i b :=
    Signs.eigen D.modes i (pick D.h b)
  simp only [← mul_div_assoc,← Finset.sum_div,hq,mul_div_cancel_right₀ _ hn] at ht
  exact hi ht

theorem thirteen {f : V} (hp : Signs.Positive D.modes f)
    {s : Finset V} (hs : s ⊆ D.pairs f) (ha : ∀ i ∈ s, D.amp i a = 0)
    (hk : 2 ≤ s.card) : 13 ≤ Fintype.card V := by
  obtain ⟨i,hi,j,hj,hn⟩ := one_lt_card.mp hk
  have ht : 1 < (univ : Finset D.L).card := by rw [card_univ,D.count]; decide
  obtain ⟨b,_,hb⟩ := exists_mem_ne ht a
  obtain ⟨c,hc,hcb⟩ := D.third hb.symm
  have hpb := D.multiples hp (hs hi) (hs hj) hn (ha i hi) (ha j hj) hb
  have hpc := D.multiples hp (hs hi) (hs hj) hn (ha i hi) (ha j hj) hc
  have hne := D.unequal (D.free (hs hi)) (ha i hi) hb.symm hc.symm hcb.symm
  have he := size_sum D.h
  rw [D.sum_three hb.symm hc.symm hcb.symm] at he
  have := pos D.h a
  have := pos D.h b
  have := pos D.h c
  omega

end Frame

end A57.Triple
end
