import A57.Spin.Actions
import A57.Spin.Energies
import Witness.Transform

/-!
# The two kinds of Fourier blocks
-/
set_option autoImplicit false
noncomputable section
namespace A57.Spin
open Finset Matrix
open scoped Classical

open A57.Witness SpectralMixing

variable {l : ℕ}

abbrev Charges (l : ℕ) := Dir l → Bool → ℤ

inductive Panel (l : ℕ)
  | flat (f : Charges l)
  | bent (h : Bool) (d : Dir l → ℤ)

namespace Panel

def coeff : Panel l → Side l → Dir l → Bool → ℝ
  | flat f, v, i, b => f i (v.2 ^^ b)
  | bent h d, v, i, b => (d i : ℝ) * (coefficient h v i b : ℝ) / 2

def vector : Panel l → Side l → Side l → ℝ
  | flat _, v, t => Transform.scale (l+1) * uniform v t
  | bent h _, v, t => Transform.scale l * amplitude h v t

def trace (f : Charges l) (t : Side l) (i : Dir l) :=
  low i t * f i false + low i t * pm t.2 * f i true

def energy (e : ℤ) : Panel l → Side l → ℝ
  | flat f, t => ((e + ∑ i, trace f t i : ℤ) : ℝ)
  | bent _ d, t => wave (code l) e (fun i => high i t * d i)

def slope : Panel l → Side l → ℝ
  | flat _, _ => 0
  | bent _ _, t => pm t.2

theorem norm (P : Panel l) (t : Side l) : ∑ v, P.vector v t ^ 2 = 1 := by
  cases P with
  | flat f =>
    simp only [vector,mul_pow,uniform_sq,mul_one,sum_const,card_univ,card_side,
      nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact (mul_comm _ _).trans (Transform.scale_sq _)
  | bent h d =>
    rw [Fintype.sum_prod_type]
    simp only [vector,mul_pow,← mul_sum,amplitude,coord_pair _ (spinor_norm _ _ _),
      sum_const,card_univ,card_bits,nsmul_eq_mul,mul_one,Nat.cast_pow,Nat.cast_ofNat]
    exact (mul_comm _ _).trans (Transform.scale_sq _)

theorem entry (P : Panel l) (v t : Side l) :
    (2:ℝ)^(l+1) * P.vector v t ^ 2 = 1 + P.slope t * level v := by
  cases P with
  | flat f =>
    rw [vector,mul_pow,uniform_sq,mul_one,mul_comm,Transform.scale_sq,slope,zero_mul,add_zero]
  | bent h d =>
    rw [vector,mul_pow,pow_succ',← mul_assoc,mul_assoc (2:ℝ) ((2:ℝ)^l),
      mul_comm ((2:ℝ)^l) (Transform.scale l ^ 2),Transform.scale_sq,mul_one,
      profile,slope]

theorem eigen (P : Panel l) (e : ℤ) (v t : Side l) :
    e * P.vector v t + (∑ i, ∑ b, P.coeff v i b * P.vector (hop v.1 i,b) t) =
      energy e P t * P.vector v t := by
  cases P with
  | flat f =>
    have h (i : Dir l) : (∑ b, (f i (v.2 ^^ b) : ℝ) *
        (Transform.scale (l+1) * uniform (hop v.1 i,b) t)) =
        (trace f t i : ℝ) * (Transform.scale (l+1) * uniform v t) := by
      simp only [mul_left_comm _ (Transform.scale _),← mul_sum,flat_action,trace]
    simp only [energy,coeff,vector,h,← sum_mul,Int.cast_add,Int.cast_sum,add_mul]
  | bent h d =>
    have hh (i : Dir l) : (∑ b, ((d i : ℝ) * (coefficient h v i b : ℝ) / 2) *
        (Transform.scale l * amplitude h (hop v.1 i,b) t)) =
        (((high i t * d i : ℤ) : ℝ) * length (code l i) / 2) *
          (Transform.scale l * amplitude h v t) := by
      calc
        _ = ((d i : ℝ) * Transform.scale l / 2) *
            ∑ b, (coefficient h v i b : ℝ) * amplitude h (hop v.1 i,b) t := by
              rw [mul_sum]
              exact sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [action,Int.cast_mul]; ring
    simp only [energy,wave,coeff,vector,hh,← sum_mul,add_mul]

theorem degree (e : ℤ) (h : Bool) (d : Dir l → ℤ) (hd : ∀ i, d i ≠ 0)
    (t : Side l) : (minpoly ℚ (energy e (bent h d) t)).natDegree = 2^(l+1) := by
  rw [energy,← show Fintype.card (Dir l) = l+1 by simp [Dir]]
  apply high_degree
  intro i
  refine mul_ne_zero ?_ (hd i)
  intro hu
  have := high_abs i t
  simp [hu] at this

end Panel

end A57.Spin
end
