import A57.Lift.Shift

/-!
# The shift product identity after substitution
-/
set_option autoImplicit false
noncomputable section
namespace A57.Lift
open Finset Matrix
open scoped Classical

open Polynomial
variable {S : Type*} [CommRing S]

theorem paired {d : ℕ} (b : ℕ) (p : ℤ[X]) (z : S) (hz : z^2 = d) :
    (shiftNorm d b p).map (algebraMap ℤ S) =
      (p.map (algebraMap ℤ S)).comp (X+C ((b:S)*z)) *
      (p.map (algebraMap ℤ S)).comp (X+C ((b:S)*(-z))) := by
  rw [expandAt_spec b p z hz,expandAt_spec (d := d) b p (-z) (by rw [neg_sq,hz])]
  simp only [shiftNorm,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_mul,
    Polynomial.map_natCast,_root_.map_natCast,_root_.map_neg]
  have h : C z ^ 2 = (d:S[X]) := by rw [← C_pow,hz,_root_.map_natCast]
  rw [← h]
  ring

theorem shifted {d : ℕ} (b : ℕ) (p : ℤ[X]) (z : S) (hz : z^2 = d) (t : S[X]) :
    ((shiftNorm d b p).map (algebraMap ℤ S)).comp t =
      (p.map (algebraMap ℤ S)).comp (t+C ((b:S)*z)) *
      (p.map (algebraMap ℤ S)).comp (t+C ((b:S)*(-z))) := by
  rw [paired b p z hz]
  simp only [Polynomial.mul_comp,Polynomial.comp_assoc,Polynomial.add_comp,X_comp,C_comp]

end A57.Lift
end
