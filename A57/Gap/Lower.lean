import A57.Gap.Margins

/-!
# Excluding every order from five through 127

This brings together the upper bounds from the graph and the lower
bounds on the costs of all its integer and noninteger modes.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Signs
open Matrix Finset SpectralMixing A57.Order
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : Modes (G.adjMatrix ℝ)}
open A57.Gap
namespace Sides
variable (S : Sides D) {i j f : V}

theorem ceiling (hp : Positive D f) (hr : Repeats D) (P : ℕ)
    (hm : P ≤ maximum S.bandIndex) (hl : base S.bandIndex*S.reserve ≤ P) :
    S.allowance (base S.bandIndex) (extra S.bandIndex) P ≤
      (integerLoss S.bandIndex P:ℝ) + planeLoss S.bandIndex P :=
  (S.grants hr hp hl).trans (add_le_add (S.integer_sum hp hr _ _ hm) (S.plane_sum hp hr _ hm))

theorem equal_gap (hp : Positive D f) (hr : Repeats D) (he : S.size false = S.size true)
    (lo : 8 ≤ Fintype.card V) (hi : Fintype.card V ≤ 120) : False := by
  obtain ⟨P,hl,hm,hP⟩ := equal_margin (Fintype.card V) (by exact_mod_cast lo) (by exact_mod_cast hi)
  have h := S.band_one.mpr he
  have hs : S.reserve = 10 := by rw [reserve,if_pos he]
  have hc := S.ceiling hp hr P (by rwa [h]) (by rwa [h,hs])
  rw [h,allowance,hs] at hc
  simp only [base,extra,if_true,Nat.cast_ofNat] at hc
  apply hP.not_ge
  refine le_trans (le_of_eq ?_) hc
  rw [← S.sizes,he]
  push_cast
  ring

theorem unequal_gap (hp : Positive D f) (hr : Repeats D) (he : S.size false ≠ S.size true)
    (lo : Fintype.card V = 6 ∨ 8 ≤ Fintype.card V) (hi : Fintype.card V ≤ 128) : False := by
  have hd : S.bandIndex = 2 ∨ S.bandIndex = 3 := by
    have h := mt S.band_one.mp he
    have hl := S.band_pos
    have hu : S.bandIndex ≤ 3 := min_le_right _ _
    omega
  have ha : S.reserve ≤ 16 := by unfold reserve; split_ifs <;> decide
  have hb : base S.bandIndex = 1 := by rw [base,if_neg (mt S.band_one.mp he)]
  have hx : extra S.bandIndex = 0 := by rw [extra,if_neg (mt S.band_one.mp he)]
  have hm : maximum S.bandIndex = 169 := by rw [maximum,if_neg (mt S.band_one.mp he)]
  have hl : (Fintype.card V:ℝ) = 6 ∧ (S.reserve:ℝ) = 16 ∨ 8 ≤ (Fintype.card V:ℝ) := by
    rcases lo with hn|hn
    · exact Or.inl ⟨by exact_mod_cast hn,by simp [reserve,he,hn]⟩
    · exact Or.inr (by exact_mod_cast hn)
  obtain ⟨P,h₁,h₂,hP⟩ := unequal_margin _ _ (Nat.cast_nonneg _) (by exact_mod_cast hi) hl
  have hc := S.ceiling hp hr P (by rwa [hm]) (by rw [hb,one_mul]; omega)
  apply (hP _ hd).not_ge
  simpa [allowance,hb,hx] using hc

include S in
theorem lower (hc : G.Connected) (hr : Repeats D) :
    Fintype.card V = 4 ∨ 128 ≤ Fintype.card V := by
  obtain ⟨i,hp⟩ := D.connected_column hc
  have hf := S.even_size hp hr false
  have ht := S.even_size hp hr true
  have pf := S.size_pos false
  have pt := S.size_pos true
  have he := S.sizes
  rw [Nat.even_iff] at hf ht
  by_contra! hn
  by_cases h : S.size false = S.size true
  · have hu : Fintype.card V ≤ 120 := by
      by_contra! hh
      obtain ⟨j,k,P⟩ := S.patterns hc (by omega)
      have h4 : 4 ∣ S.size false := P.divisible _
      omega
    exact S.equal_gap hp hr h (by omega) hu
  · exact S.unequal_gap hp hr h (by omega) (by omega)

end Sides
end A57.Signs
end
