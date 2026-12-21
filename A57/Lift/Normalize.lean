import A57.Lift.Approx

/-!
# Normalizing a difference with a coordinate outside twice the ring
-/
set_option autoImplicit false
noncomputable section
namespace A57.Lift
open Finset Matrix
open scoped Classical

open IsLocalRing
variable {V : Type*} [Fintype V] {R : ValuationSubring ℝ}

theorem top (h : V → R) (hn : ¬ ∀ u, (2:R) ∣ h u) :
    ∃ (w : V) (z : V → R) (a t : R), a ≠ 0 ∧ z w = 1 ∧
      residue R t = 0 ∧ a*t = 2 ∧ ∀ u, h u = a*z u := by
  obtain ⟨v,hv⟩ := not_forall.mp hn
  obtain ⟨w,_,hw⟩ := exists_max_image univ (fun i => R.valuation (h i).val)
    ⟨v,mem_univ v⟩
  have hd (u : V) : h w ∣ h u := (divides _ _).mpr (hw u (mem_univ _))
  have hh : ¬ (2:R) ∣ h w := fun he => hv (dvd_trans he (hd v))
  have he : h w ≠ 0 := fun eq => hh (by rw [eq]; exact dvd_zero _)
  obtain ⟨t,ht,ht'⟩ := ratio hh
  choose z hz using hd
  exact ⟨w,z,h w,t,he,mul_left_cancel₀ he ((hz w).symm.trans (mul_one _).symm),
    ht',ht.symm,hz⟩

theorem scale_identity {r s x y a t z : R}
    (ht : a*t = 2) (hz : x-r*y = a*z) :
    x^2 - (r^2+4*s)*y^2 = a^2*(z^2+t*r*y*z-t^2*s*y^2) := by
  rw [show x = a*z+r*y from sub_eq_iff_eq_add.mp hz]
  linear_combination (-a*r*y*z+(a*t+2)*s*y^2) * ht

end A57.Lift
end
