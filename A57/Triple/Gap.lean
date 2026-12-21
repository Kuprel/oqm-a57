import A57.Triple.Product

/-!
# Differences of radii cost at least twice the least possible radius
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

theorem half_sum (i j : V) (t : D.L) (u : V) :
    whole (((D.countIn i t u:ℝ) + D.countIn j t u) / 2) := by
  obtain ⟨k,hk⟩ := D.same_parity i j t u
  have he : (D.countIn i t u:ℝ) - D.countIn j t u = k + (k:ℝ) := by exact_mod_cast hk
  exact ⟨k+D.countIn j t u,by rw [Int.cast_add]; linarith⟩

theorem half_term (hi : ¬whole (D.z i)) (hj : ¬whole (D.z j))
    (hc : D.cut i t) (hd : D.cut j t) (u : V) :
    whole (((D.radius i - D.radius j)/2) *
      ((D.outside i t u - D.outside j t u)/2)) := by
  by_cases hu : index D.h u = t
  · exact ⟨0,by simp [outside,hu]⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (D.outside_sq hj hi hd hc u) with e|e
  · exact ⟨0,by simp [e]⟩
  convert D.half_sum i j t u using 1
  rw [← D.signed_count hi hc u hu,← D.signed_count hj hd u hu,e]
  ring

theorem half_diff (hi : ¬whole (D.z i)) (hj : ¬whole (D.z j))
    (hc : D.cut i t) (hd : D.cut j t) : whole (((D.radius i - D.radius j)/2)^2) := by
  convert integral_adj G (pick D.h t) (D.half_term hi hj hc hd) using 1
  rw [sq]
  conv_lhs => rhs; rw [D.radius_value hi hc,D.radius_value hj hd]
  simp only [← sum_sub_distrib,Finset.sum_div,Finset.mul_sum]
  exact sum_congr rfl fun u _ => by ring

theorem gap (hi : ¬whole (D.z i)) (hj : ¬whole (D.z j))
    (hc : D.cut i t) (hd : D.cut j t) (hn : D.radius i ≠ D.radius j) :
    8 ≤ (D.radius i - D.radius j)^2 := by
  have hir : ¬rat ((D.radius i - D.radius j)/2) := by
    intro hr
    have hm := rational_whole (D.product hi hi hc hc)
    have hp := rational_whole (D.product hi hj hc hd)
    apply D.radius_irr hi
    convert (hm.sub hp).div (hr.add hr) using 1
    have he : (D.radius i - D.radius j) / 2 + (D.radius i - D.radius j) / 2 =
        D.radius i - D.radius j := by ring
    rw [he,eq_div_iff (sub_ne_zero.mpr hn)]
    ring
  have he := square_lower hir (D.half_diff hi hj hc hd)
  nlinarith

end Frame

end A57.Triple
end
