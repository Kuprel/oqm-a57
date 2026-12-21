import A57.Parity

/-!
# Integral formulas for a shift by a square root
-/
set_option autoImplicit false
noncomputable section
namespace A57.Lift
open Finset Matrix
open scoped Classical

open Polynomial
variable {S : Type*} [CommRing S]

def powers (d b : ℕ) : ℕ → ℤ[X] × ℤ[X]
  | 0 => (1,0)
  | n+1 =>
    let (f,g) := powers d b n
    (X*f+C (b:ℤ)*C (d:ℤ)*g,X*g+C (b:ℤ)*f)

def expandAt (d b : ℕ) (p : ℤ[X]) : ℤ[X] × ℤ[X] :=
  ((∑ j ∈ range (p.natDegree+1), C (p.coeff j)*(powers d b j).1),
   (∑ j ∈ range (p.natDegree+1), C (p.coeff j)*(powers d b j).2))

def shiftNorm (d b : ℕ) (p : ℤ[X]) : ℤ[X] :=
  (expandAt d b p).1^2 - C (d:ℤ)*(expandAt d b p).2^2

def test (p : ℤ[X]) (a b c : ℕ) : ℤ[X] :=
  (shiftNorm 3 c (shiftNorm 2 b p)).comp (2*X+C (a:ℤ))

theorem powers_spec {d : ℕ} (b : ℕ) (z : S) (hz : z^2 = d) (n : ℕ) :
    (X+C ((b:S)*z))^n =
      (powers d b n).1.map (algebraMap ℤ S) +
      C z * (powers d b n).2.map (algebraMap ℤ S) := by
  induction n with
  | zero => simp [powers]
  | succ n ih =>
    rw [pow_succ,ih]
    have h : C z ^ 2 = (d:S[X]) := by rw [← C_pow,hz,_root_.map_natCast]
    simp only [powers,Polynomial.map_add,Polynomial.map_mul,map_X,Polynomial.map_natCast,
      _root_.map_natCast,_root_.map_mul]
    rw [← h]
    ring

theorem expandAt_spec {d : ℕ} (b : ℕ) (p : ℤ[X]) (z : S) (hz : z^2 = d) :
    (p.map (algebraMap ℤ S)).comp (X+C ((b:S)*z)) =
      (expandAt d b p).1.map (algebraMap ℤ S) +
      C z * (expandAt d b p).2.map (algebraMap ℤ S) := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  simp only [expandAt,Polynomial.map_sum,Polynomial.sum_comp,Polynomial.mul_comp,Polynomial.map_mul,map_C,
    C_comp,Polynomial.map_pow,map_X,pow_comp,X_comp,Finset.mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [powers_spec b z hz i]
  ring

end A57.Lift
end
