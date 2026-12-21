import Witness.Stencils
import Witness.Bands
import Witness.Seed

/-!
# Signed mixtures and their binary connections
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset JointLift
namespace Many
variable {r u g m n b t : ℕ}

variable {K : Type} [Fintype K] [DecidableEq K]

open Signals Seed
namespace Stencil
variable [Nonempty K] {G : Grid K} (S T : Stencil G n)

def Legal (f g : Word 4 → ℤ) (s : ℤ) :=
  ∀ p, (|f p| = 1 ∧ s*g p = 0) ∨ (f p = 0 ∧ |s*g p| = 1)

def combine (f g : Word 4 → ℤ) (s : ℤ) (h : Legal f g s) : Stencil G (n+4) where
  raw := fun z x y =>
    let p := (parts n 4 z).1
    let a := (parts n 4 z).2
    (f p:ℝ)*S.raw a x y + ((s*g p:ℤ):ℝ)*T.raw a x y
  signs := by
    intro z x y
    simp only
    rcases h (parts n 4 z).1 with ⟨hs,hg⟩|⟨hf,ht⟩
    · simp only [hg,Int.cast_zero,zero_mul,add_zero,abs_mul,S.signs,mul_one]
      exact_mod_cast hs
    · simp only [hf,Int.cast_zero,zero_mul,zero_add,abs_mul,T.signs,mul_one]
      exact_mod_cast ht
  symm := fun z x y => by simp only [S.symm _ x y,T.symm _ x y]
  coeff := fun i => mix f g (S.coeff i) (T.coeff i) s
  acts := by
    intro z x i
    simp only [mix,add_mul,sum_add_distrib,mul_assoc,← mul_sum,S.acts,T.acts,
      Int.cast_add,Int.cast_mul]
    ring

def band : Band G.matrix n where
  raw := fun z => Matrix.of fun x y => (1 + S.raw z x y)/2
  binary := by
    intro z x y
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (S.signs z x y) with h|h <;> norm_num [h]
  symmetric := by
    intro z x y
    simp only [Matrix.of_apply,S.symm z x y]
  coeff := fun i z => (if i = G.unit then (G.volume univ:ℤ)/2 else 0) + S.coeff i z
  action := by
    intro z x i
    simp only [Matrix.of_apply,div_mul_eq_mul_div,← sum_div,add_mul,one_mul,
      sum_add_distrib,G.ones x,S.acts,Int.cast_add]
    have he : 2*((((G.volume univ:ℤ)/2):ℤ):ℝ) = G.volume univ := by
      exact_mod_cast (show 2*((G.volume univ:ℤ)/2) = G.volume univ by
        have := G.divides univ_nonempty
        omega)
    by_cases hi : i = G.unit
    · simp only [hi,↓reduceIte]
      rw [← he]
      ring
    · simp only [hi,↓reduceIte,Int.cast_zero]
      ring

theorem spectrum (q : Word n) (i : G.Label) :
    S.band.value q i = (if q = zero _ ∧ i = G.unit then ((G.volume univ:ℤ)/2)*2^n else 0)
      + fourier (S.coeff i) q := by
  have ht : ∑ x, char q x = if q = zero _ then 2^n else 0 := by
    simpa [Word.at_zero] using Word.orthogonal q (zero _)
  simp only [Band.value,band,fourier,mul_add,sum_add_distrib,← sum_mul,ht]
  by_cases hq : q = zero _
  · by_cases hi : i = G.unit <;> simp [hq,hi,mul_comm]
  · simp [hq]

end Stencil

end Many
end A57.Witness
end
