import A57.Lift.Product
import A57.Lift.Digits

/-!
# Combining the four shifts in the valuation ring
-/
set_option autoImplicit false
noncomputable section
namespace A57.Lift
open Finset Matrix
open scoped Classical

open Polynomial
variable {R : ValuationSubring ℝ}

theorem four {p : ℤ[X]} {a b c k : ℕ}
    (h : ∀ r s : R, r^2 = 2 → s^2 = 3 →
      (2:R[X])^k ∣ (p.map (algebraMap ℤ R)).comp (2*X+C (point a b c r s))) :
    (2:R[X])^(4*k) ∣ (test p a b c).map (algebraMap ℤ R) := by
  obtain ⟨r,hr⟩ := root (2:R) (by rw [_root_.map_ofNat]; norm_num)
  obtain ⟨s,hs⟩ := root (3:R) (by rw [_root_.map_ofNat]; norm_num)
  have ht (u v : R) (hu : u^2 = 2) (hv : v^2 = 3) :
      (2:R[X])^k ∣ (p.map (algebraMap ℤ R)).comp
        (2*X+(a:R[X])+C ((c:R)*v)+C ((b:R)*u)) := by
    convert h u v hu hv using 2
    rw [point,_root_.map_add,_root_.map_add,_root_.map_natCast]
    ring
  have h2 (v : R) (hv : v^2 = 3) :
      (2:R[X])^(k+k) ∣ ((shiftNorm 2 b p).map (algebraMap ℤ R)).comp
        (2*X+(a:R[X])+C ((c:R)*v)) := by
    rw [shifted (d := 2) b p r (by simpa using hr),pow_add]
    exact mul_dvd_mul (ht r v hr hv) (ht (-r) v (by rw [neg_sq,hr]) hv)
  rw [test,Polynomial.map_comp,shifted (d := 3) c _ s (by simpa using hs)]
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_ofNat,
    _root_.map_natCast,Polynomial.map_natCast,map_X]
  rw [show 4*k = (k+k)+(k+k) by omega,pow_add]
  exact mul_dvd_mul (h2 s hs) (h2 (-s) (by rw [neg_sq,hs]))

end A57.Lift
end
