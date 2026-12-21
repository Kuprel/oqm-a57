import A57.Gap.Ranges

/-!
# The integer contribution

The absolute odd shift identifies an integer energy, with multiplicity
one or two. In the second case both lines are supported, so both pay
the additional within-class weight.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Signs
open Matrix Finset SpectralMixing A57.Order
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : Modes (G.adjMatrix ℝ)}
open A57.Gap

theorem truncated (m n : ℕ) : (m:ℝ)-n ≤ ((m-n:ℕ):ℝ) := by
  by_cases h : n ≤ m
  · rw [Nat.cast_sub h]
  · have e : (m:ℝ) < n := by exact_mod_cast lt_of_not_ge h
    exact (sub_nonpos.mpr e.le).trans (Nat.cast_nonneg _)

theorem one_allow (d P j : ℕ) :
    (P:ℝ) - base d * (j:ℝ)^2 ≤ (loss d P j:ℕ) := by
  have h := (truncated P (base d*j^2)).trans (Nat.cast_le.mpr
    (show P-base d*j^2 ≤ loss d P j from le_max_left _ _))
  simpa only [Nat.cast_mul,Nat.cast_pow] using h

theorem two_allow (d P j : ℕ) :
    2*(P:ℝ) - 2*((base d:ℝ)+extra d)*j^2 ≤ (loss d P j:ℕ) := by
  have h := (truncated (2*P) (2*(base d+extra d)*j^2)).trans (Nat.cast_le.mpr
    (show 2*P-2*(base d+extra d)*j^2 ≤ loss d P j from le_max_right _ _))
  simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_pow] using h

theorem odd_member {d P j : ℕ} (hj : Odd j) (hm : P ≤ maximum d)
    (hl : 0 < loss d P j) : j ∈ oddList := by
  have hb : j < 17 := by
    by_contra! h
    have hq : 289 ≤ j^2 := by nlinarith
    simp only [base,extra,maximum,loss] at hm hl
    split_ifs at hm hl <;> omega
  simp [oddList]
  obtain ⟨k,hk⟩ := hj
  omega

namespace Sides
variable (S : Sides D) {i j f : V}

include S in
theorem parity_unique (hr : Repeats D) (hi : whole (D.energy i)) (hj : whole (D.energy j))
    (he : cost (D.energy i) = cost (D.energy j)) :
    D.energy i = D.energy j := by
  obtain ⟨a,b,h,hab⟩ := hr
  obtain ⟨m,hm⟩ := S.same_parity h hab
  obtain ⟨x,hx⟩ := hi
  obtain ⟨y,hy⟩ := hj
  rw [hx,hy] at he ⊢
  rw [same_value he (by simpa using (hm i x hx).sub (hm j y hy))]

include S in
theorem fiber_size (t : Finset V) (j : ℕ) (h : ∀ i ∈ t,
    whole (D.energy i) ∧ cost (D.energy i) = (j:ℝ)^2) :
    t.card ≤ 2 := by
  obtain ⟨P,hp⟩ := S.colors
  rw [← Fintype.card_bool,← card_univ]
  apply card_le_card_of_injOn (fun i => decide (P i)) (fun _ _ => mem_univ _)
  intro i hi k hk he
  exact hp i k (h i hi).1 (h k hk).1 ((h i hi).2.trans (h k hk).2.symm) (by simpa using he)

theorem single_bill_le (hp : Positive D f) (hr : Repeats D) (d P j : ℕ)
    (t : Finset V) (h : ∀ i ∈ t,
      whole (D.energy i) ∧ cost (D.energy i) = (j:ℝ)^2) :
    (∑ i ∈ t, ((P:ℝ) - S.bill (base d) (extra d) i)) ≤ loss d P j := by
  have hc := S.fiber_size t j h
  rcases (show t.card = 0 ∨ t.card = 1 ∨ t.card = 2 by omega) with ht|ht|ht
  · rw [card_eq_zero.mp ht,sum_empty]
    exact Nat.cast_nonneg _
  · obtain ⟨i,rfl⟩ := card_eq_one.mp ht
    rw [sum_singleton,bill,(h i (mem_singleton_self _)).2]
    refine le_trans ?_ (one_allow d P j)
    exact sub_le_sub_left (le_add_of_nonneg_right
      (mul_nonneg (Nat.cast_nonneg _) (S.inside_nonneg i))) _
  · obtain ⟨i,k,hne,rfl⟩ := card_eq_two.mp ht
    obtain ⟨hi,he⟩ := h i (by simp)
    obtain ⟨hk,hg⟩ := h k (by simp)
    have eq := S.parity_unique hr hi hk (he.trans hg.symm)
    obtain ⟨b,hb⟩ := S.lone hne eq
    obtain ⟨c,hc⟩ := S.lone hne.symm eq.symm
    rw [sum_pair hne,bill,bill,S.supported_inside hp hb,S.supported_inside hp hc,he,hg]
    exact le_trans (le_of_eq (by ring)) (two_allow d P j)

end Sides
end A57.Signs
end
