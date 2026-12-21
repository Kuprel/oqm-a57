import A57.Spin.Angles
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The real coordinate of a product of rotations
-/
set_option autoImplicit false
noncomputable section
namespace A57.Spin
open Finset Matrix
open scoped Classical

open scoped ComplexConjugate

theorem rotor_norm (n : ℕ) (b : Bool) : Complex.normSq (rotor n b) = length n ^ 2 := by
  rw [Complex.normSq_apply,rotor_re,rotor_im,norm_step]
  cases b <;> simp [pm] <;> ring

def unitTurn (n : ℕ) (b : Bool) : ℂ := rotor n b / (length n : ℂ)

theorem unitTurn_norm (n : ℕ) (b : Bool) : Complex.normSq (unitTurn n b) = 1 := by
  rw [unitTurn,map_div₀,rotor_norm,Complex.normSq_ofReal,← sq,
    div_self (pow_ne_zero _ (length_pos n).ne')]

theorem cancel_conj {z : ℂ} (h : Complex.normSq z = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj,h,Complex.ofReal_one]

theorem conjugated (n : ℕ) (b : Bool) : conj (unitTurn n b) = unitTurn n (!b) := by
  rw [unitTurn,unitTurn,map_div₀,rotor_conj,Complex.conj_ofReal]

theorem opposites (n : ℕ) (b : Bool) : unitTurn n b * unitTurn n (!b) = 1 := by
  rw [← conjugated]
  exact cancel_conj (unitTurn_norm _ _)

theorem unit_scaled (n : ℕ) (b : Bool) :
    (length n : ℂ) * unitTurn n b = rotor n b := by
  rw [unitTurn,mul_div_cancel₀ _ (by exact_mod_cast (length_pos n).ne')]

theorem square_norm {z : ℂ} (h : Complex.normSq (z^2) = 1) : Complex.normSq z = 1 := by
  rw [map_pow] at h
  nlinarith [Complex.normSq_nonneg z]

def half (z : ℂ) : ℂ := (IsAlgClosed.exists_pow_nat_eq z (by decide : 0 < 2)).choose

@[simp] theorem half_sq (z : ℂ) : half z ^ 2 = z :=
  (IsAlgClosed.exists_pow_nat_eq z (by decide : 0 < 2)).choose_spec

theorem half_norm {z : ℂ} (h : Complex.normSq z = 1) : Complex.normSq (half z) = 1 :=
  square_norm (by rw [half_sq,h])

theorem determined {z w : ℂ} (hz : Complex.normSq z = 1) (hw : Complex.normSq w = 1)
    (h : z.re = w.re) : z = w ∨ z = conj w := by
  rw [Complex.normSq_apply,h] at hz
  rw [Complex.normSq_apply] at hw
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show z.im ^ 2 = w.im ^ 2 by linarith) with e|e
  · exact Or.inl (Complex.ext h e)
  · exact Or.inr (Complex.ext h e)

variable {I : Type} [Fintype I] (k : I ↪ ℕ)

def orbit (b : I → Bool) := ∏ i, unitTurn (k i) (b i)

theorem orbit_norm (b : I → Bool) : Complex.normSq (orbit k b) = 1 := by
  simp [orbit,map_prod,unitTurn_norm]

theorem orbit_conj (b : I → Bool) : conj (orbit k b) = orbit k (fun i => !(b i)) := by
  simp only [orbit,map_prod,conjugated]

theorem restore (b : I → Bool) :
    (↑(∏ i, length (k i)) : ℂ) * orbit k b = turn k b univ := by
  rw [Complex.ofReal_prod,orbit,← prod_mul_distrib]
  simp only [unit_scaled,turn]

theorem orbit_injective : Function.Injective (orbit k) := by
  intro a b he
  have ht : turn k a univ = turn k b univ := by rw [← restore,← restore,he]
  exact funext (fun i => read_turn k a b univ ht i (mem_univ _))

theorem sign_level (a b : I → Bool) (s t : Bool)
    (he : (pm s : ℝ) * (orbit k a).re = (pm t : ℝ) * (orbit k b).re) :
    s = t ∧ (a = b ∨ a = fun i => !(b i)) := by
  have hh := congrArg (fun x => (∏ i, length (k i)) * x) he
  change _ * ((pm s : ℝ) * (orbit k a).re) = _ * ((pm t : ℝ) * (orbit k b).re) at hh
  rw [mul_left_comm _ (pm s:ℝ),mul_left_comm _ (pm t:ℝ),← Complex.re_ofReal_mul _ (orbit k a),
    ← Complex.re_ofReal_mul _ (orbit k b),restore,restore] at hh
  obtain ⟨p,_,hp,_⟩ := coarse k a univ 4 (fun i _ => step_four _)
  obtain ⟨q,_,hq,_⟩ := coarse k b univ 4 (fun i _ => step_four _)
  rw [hp,hq] at hh
  have hi : pm s * (1+4*p) = pm t * (1+4*q) := by exact_mod_cast hh
  have hst : s = t := by
    cases s <;> cases t <;> simp [pm] at hi ⊢ <;> omega
  subst t
  have hn : (pm s : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (pm_ne _)
  refine ⟨rfl,?_⟩
  rcases determined (orbit_norm k a) (orbit_norm k b) (mul_left_cancel₀ hn he) with e|e
  · exact Or.inl (orbit_injective k e)
  · rw [orbit_conj] at e
    exact Or.inr (orbit_injective k e)

end A57.Spin
end
