import A57.Triple.Count

/-!
# Products of radii from signed neighbor counts
-/
set_option autoImplicit false
noncomputable section
namespace A57.Triple
open Finset Matrix
open scoped Classical

open SpectralMixing A57.Order A57.Order.RootCode A57.Peak
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem rational_whole {x : ℝ} (h : whole x) : rat x := by
  obtain ⟨n,rfl⟩ := h
  exact ⟨n,by simp⟩

omit [DecidableEq V] in
theorem integral_adj (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) {x : V → ℝ}
    (h : ∀ u, whole (x u)) : whole (∑ u, G.adjMatrix ℝ u v * x u) := by
  choose n hn using h
  refine ⟨∑ u, G.adjMatrix ℤ u v * n u,?_⟩
  rw [Int.cast_sum]
  refine sum_congr rfl fun u _ => ?_
  by_cases e : G.Adj u v <;> simp [SimpleGraph.adjMatrix_apply,e,hn]

namespace Frame
variable (D : Frame G) {i j : V} {t : D.L}

theorem same_parity (i j : V) (t : D.L) (v : V) :
    Even (D.countIn i t v - D.countIn j t v) := by
  rw [countIn,countIn,← sum_sub_distrib]
  apply even_sum
  intro u _
  rw [← mul_sub]
  apply Even.mul_left
  unfold inner
  split
  · rcases D.pm i u with e|e <;> rcases D.pm j u with g|g <;>
      rw [e,g] <;> norm_num [Int.even_iff]
  · simp

theorem signed_count (hi : ¬whole (D.z i)) (hc : D.cut i t)
    (u : V) (hu : index D.h u ≠ t) :
    D.radius i * D.outside i t u = (D.countIn i t u:ℝ) := by
  simpa only [inner,if_neg hu,Int.cast_zero,mul_zero,zero_add] using (D.counted hi hc u).1.symm

theorem product (hi : ¬whole (D.z i)) (hj : ¬whole (D.z j)) (hc : D.cut i t)
    (hd : D.cut j t) : whole (D.radius i * D.radius j) := by
  rw [D.radius_value hj hd,Finset.mul_sum]
  simp only [mul_left_comm (D.radius i) (G.adjMatrix ℝ _ _)]
  apply integral_adj
  intro u
  by_cases hu : index D.h u = t
  · exact ⟨0,by simp [outside,hu]⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (D.outside_sq hj hi hd hc u) with he|he
  · exact ⟨D.countIn i t u,by rw [he,D.signed_count hi hc u hu]⟩
  · exact ⟨-D.countIn i t u,by rw [he,mul_neg,D.signed_count hi hc u hu,Int.cast_neg]⟩

theorem min_radius (hi : ¬whole (D.z i)) (hc : D.cut i t) :
    2 ≤ D.radius i ^ 2 := by
  apply square_lower (D.radius_irr hi)
  rw [sq]
  exact D.product hi hi hc hc

end Frame

end A57.Triple
end
