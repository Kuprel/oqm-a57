import A57.Triple.Cover

/-!
# Orthogonal signs in a separated class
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

variable {a t : D.L}

theorem separate_sum (hi : ¬whole (D.z i)) (hc : D.cut i t)
    (hn : D.code.block i ≠ D.code.block j) (hj : D.amp j t ≠ 0) :
    D.overlap i j t = 0 := by
  obtain ⟨c,hs,he⟩ := D.shape hi hc
  have hc' : c ≠ 0 := by intro hz; rw [hz] at hs; norm_num at hs
  have hp := D.orthogonal hn (D.refl i) (D.refl j)
  have hq := D.orthogonal hn (D.within i) (D.refl j)
  have hh := congrArg (fun x : ℝ => c*x) hp
  rw [Finset.mul_sum,mul_zero] at hh
  have hv := congrArg₂ (· - ·) hh hq
  rw [← sum_sub_distrib,sub_zero,sum_eq_single t] at hv
  · rw [he,if_pos rfl] at hv
    have hz : (2*c*D.amp i t*D.amp j t)*(D.overlap i j t:ℝ) = 0 := by
      linear_combination hv
    have hnn := mul_ne_zero (mul_ne_zero (mul_ne_zero (two_ne_zero : (2:ℝ) ≠ 0) hc')
      (D.nonzero hi hc)) hj
    exact_mod_cast (mul_eq_zero.mp hz).resolve_left hnn
  · intro l _ hl
    rw [he,if_neg hl]
    ring
  · simp

theorem four (i j f : V) (t : D.L)
    (h1 : D.overlap i f t = 0) (h2 : D.overlap j f t = 0) (h3 : D.overlap i j t = 0) :
    4 ∣ size D.h t := by
  have ht : (4:ℤ) ∣ ∑ u ∈ group D.h t,
      (1 + D.sg i u * D.sg f u + D.sg j u * D.sg f u + D.sg i u * D.sg j u) := by
    refine dvd_sum fun u _ => ?_
    rcases D.pm i u with e|e <;> rcases D.pm j u with g|g <;>
      rcases D.pm f u with r|r <;> rw [e,g,r] <;> norm_num
  unfold overlap at h1 h2 h3
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,h1,h2,h3,sum_const,
    add_zero,add_zero,add_zero,nsmul_eq_mul,mul_one] at ht
  unfold size
  exact_mod_cast ht

theorem multiples {f : V} (hp : Signs.Positive D.modes f)
    (hi : i ∈ D.pairs f) (hj : j ∈ D.pairs f) (hn : i ≠ j)
    (he : D.amp i a = 0) (hg : D.amp j a = 0) (ht : t ≠ a) :
    4 ∣ size D.h t := by
  have hci := D.hidden he ht.symm
  have hcj := D.hidden hg ht.symm
  exact D.four i j f t
    (D.separate_sum (D.free hi) hci (D.pair_iff.mp hi).1 (D.positive_seen hp t))
    (D.separate_sum (D.free hj) hcj (D.pair_iff.mp hj).1 (D.positive_seen hp t))
    (D.separate_sum (D.free hi) hci (D.different hi hj hn) (D.nonzero (D.free hj) hcj))

end Frame

end A57.Triple
end
