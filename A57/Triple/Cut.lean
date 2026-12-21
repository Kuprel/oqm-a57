import A57.Triple.Wedge

/-!
# A conjugate pair separated at one level has equal square profiles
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

variable {t : D.L}

theorem shape (hi : ¬whole (D.z i)) (hc : D.cut i t) :
    ∃ c : ℝ, c^2 = 1 ∧ ∀ x : D.L, D.amp (D.mate i) x =
      if x = t then -c * D.amp i x else c * D.amp i x := by
  obtain ⟨c,hc⟩ := hc
  have h0 : 1 < (univ : Finset D.L).card := by rw [card_univ,D.count]; decide
  obtain ⟨a,_,ha⟩ := exists_mem_ne h0 t
  obtain ⟨b,hb,hba⟩ := D.third ha.symm
  have he (l : D.L) (hl : l ≠ t) :
      D.amp (D.mate i) l ^ 2 = c^2 * D.amp i l ^ 2 := by rw [hc l hl,mul_pow]
  obtain ⟨hs,hq⟩ := D.ratio_one hba (he b hb) (he a ha)
  refine ⟨c,hs,fun x => ?_⟩
  split
  · rename_i hx
    subst x
    have ht : D.amp (D.mate i) t ^ 2 = (c * D.amp i t) ^ 2 := by rw [mul_pow,hs,one_mul,hq]
    have hn : D.amp (D.mate i) t ≠ c * D.amp i t := by
      intro hh
      apply D.not_multiple hi c
      intro u
      by_cases hu : u = t
      · rwa [hu]
      exact hc u hu
    rw [neg_mul]
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp ht).resolve_left hn
  · exact hc _ (by assumption)

theorem shape_col (hi : ¬whole (D.z i)) (hc : D.cut i t) :
    ∃ c : ℝ, c^2 = 1 ∧ ∀ u, D.Q u (D.mate i) =
      if index D.h u = t then -c * D.Q u i else c * D.Q u i := by
  obtain ⟨c,hs,he⟩ := D.shape hi hc
  refine ⟨c,hs,fun u => ?_⟩
  rw [D.signed_amp (D.within i),he,D.decode i u]
  split <;> ring

theorem half (hi : ¬whole (D.z i)) (hc : D.cut i t) :
    2 * (size D.h t : ℝ) * D.amp i t ^ 2 = 1 := by
  obtain ⟨c,hs,he⟩ := D.shape_col hi hc
  have hn : c ≠ 0 := by intro hz; rw [hz] at hs; norm_num at hs
  have hi' := D.perp (D.mate_ne hi)
  have hu (u) : D.Q u (D.mate i) * D.Q u i =
      c * (D.Q u i ^ 2 - 2 * (if index D.h u = t then D.Q u i ^ 2 else 0)) := by
    rw [he]; split <;> ring
  rw [sum_congr rfl (fun u _ => hu u),← Finset.mul_sum,sum_sub_distrib,← Finset.mul_sum,
    ← sum_filter] at hi'
  have hz : ∑ u ∈ group D.h t, D.Q u i ^ 2 = size D.h t * D.amp i t ^ 2 := by
    have hw (u) (hu : u ∈ group D.h t) : D.Q u i ^ 2 = D.amp i t ^ 2 := by
      rw [D.square,(Peak.member D.h).mp hu]
    rw [sum_congr rfl hw,sum_const,nsmul_eq_mul]
    rfl
  have norm' : ∑ u, D.Q u i ^ 2 = 1 := normalized D.code i
  unfold group at hz
  rw [norm',hz] at hi'
  rw [mul_assoc]
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hi').resolve_left hn)).symm

theorem nonzero (hi : ¬whole (D.z i)) (hc : D.cut i t) : D.amp i t ≠ 0 := by
  intro he
  have hh := D.half hi hc
  rw [he] at hh
  norm_num at hh

theorem common (hi : ¬whole (D.z i)) (hj : ¬whole (D.z j))
    (hc : D.cut i t) (hd : D.cut j t) (u : V) : D.Q u i ^ 2 = D.Q u j ^ 2 := by
  have hx := D.half hi hc
  have hy := D.half hj hd
  have hp : 0 < (size D.h t:ℝ) := by exact_mod_cast pos D.h t
  have he := mul_left_cancel₀ (by positivity : (2:ℝ) * (size D.h t:ℝ) ≠ 0)
    (hy.trans hx.symm)
  rw [D.square,D.square]
  refine D.profile_at rfl he ?_ _
  intro hn
  have ht := mul_right_cancel₀ (pow_ne_zero 2 (D.nonzero hi hc)) (hx.trans hn.symm)
  have hh : 2 * size D.h t = Fintype.card V := by exact_mod_cast ht
  exact Nat.not_even_iff_odd.mpr D.odd (even_iff_two_dvd.mpr ⟨_,hh.symm⟩)

end Frame

end A57.Triple
end
