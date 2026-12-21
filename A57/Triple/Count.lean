import A57.Triple.Signed

/-!
# Projecting the adjacency onto the two supported pieces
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

def countIn (i : V) (t : D.L) (v : V) := ∑ u, G.adjMatrix ℤ u v * D.inner i t u
def countOut (i : V) (t : D.L) (v : V) := ∑ u, G.adjMatrix ℝ u v * D.outside i t u

theorem countIn_cast (i : V) (t : D.L) (v : V) :
    (D.countIn i t v:ℝ) = ∑ u, G.adjMatrix ℝ u v * (D.inner i t u:ℝ) := by
  simp only [countIn,Int.cast_sum,Int.cast_mul]
  refine sum_congr rfl fun u _ => ?_
  by_cases hu : G.Adj u v <;> simp [SimpleGraph.adjMatrix_apply,hu]

theorem counted (hi : ¬whole (D.z i)) (hc : D.cut i t) (v : V) :
    (D.countIn i t v:ℝ) = D.center i * D.inner i t v + D.radius i * D.outside i t v ∧
    D.countOut i t v = D.radius i * D.inner i t v + D.center i * D.outside i t v := by
  obtain ⟨c,hn,he⟩ := D.split_col hi hc
  have hnz := D.nonzero hi hc
  have h1 : (D.countIn i t v:ℝ) + D.countOut i t v =
      D.z i * ((D.inner i t v:ℝ) + D.outside i t v) := by
    apply mul_left_cancel₀ hnz
    have h : ∑ u, G.adjMatrix ℝ u v * D.Q u i = D.z i * D.Q v i :=
      Signs.eigen D.modes i v
    rw [(he v).1] at h
    rw [D.countIn_cast,countOut,← sum_add_distrib,Finset.mul_sum]
    calc
      _ = ∑ u, G.adjMatrix ℝ u v * D.Q u i := sum_congr rfl fun u _ => by rw [(he u).1]; ring
      _ = _ := by rw [h]; ring
  have h2 : -(D.countIn i t v:ℝ) + D.countOut i t v =
      D.z (D.mate i) * (-(D.inner i t v:ℝ) + D.outside i t v) := by
    apply mul_left_cancel₀ (mul_ne_zero hn hnz)
    have h : ∑ u, G.adjMatrix ℝ u v * D.Q u (D.mate i) =
        D.z (D.mate i) * D.Q v (D.mate i) := Signs.eigen D.modes (D.mate i) v
    rw [(he v).2] at h
    rw [D.countIn_cast,countOut,← sum_neg_distrib,← sum_add_distrib,Finset.mul_sum]
    calc
      _ = ∑ u, G.adjMatrix ℝ u v * D.Q u (D.mate i) :=
        sum_congr rfl fun u _ => by rw [(he u).2]; ring
      _ = _ := by rw [h]; ring
  unfold center radius
  constructor <;> linarith

theorem center_value (hi : ¬whole (D.z i)) (hc : D.cut i t) :
    D.center i = D.countIn i t (pick D.h t) := by
  simpa only [inner_at,out_at,Int.cast_one,mul_one,mul_zero,add_zero] using
    (D.counted hi hc (pick D.h t)).1.symm

theorem radius_value (hi : ¬whole (D.z i)) (hc : D.cut i t) :
    D.radius i = ∑ u, G.adjMatrix ℝ u (pick D.h t) * D.outside i t u := by
  simpa only [inner_at,out_at,Int.cast_one,mul_one,mul_zero,add_zero,countOut] using
    (D.counted hi hc (pick D.h t)).2.symm

end Frame

end A57.Triple
end
