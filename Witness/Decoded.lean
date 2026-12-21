import Witness.Normalized

/-!
# Separating all the quartic blocks

The large pair occurs only once. At the remaining frequencies the
radicands give the two magnitudes up to exchange. Equality modulo
256 of the shifts then suffices.
-/
set_option autoImplicit false
namespace A57.Witness.Seed
open Signals Word

variable (k : ℕ)

theorem normalized : Normalized (complete k) := by
  refine ⟨complete_odd k,at_origin k,_,bound k,?_⟩
  have hpow : (2:ℤ)^(k+11+5) ≤ 2^(Signals.length k+3) := by
    apply pow_le_pow_right₀ (by decide)
    unfold Signals.length
    omega
  rw [pow_add (2:ℤ) (k+11) 5] at hpow
  have : (0:ℤ) < 2^(k+11) := by positivity
  norm_num at hpow
  linarith

theorem agreement (E : Word (space k) → ℤ) (p : Word 4) (q : Word (Signals.length k)) :
    Compatible (spectrum (complete k) E p q) (Normalized.roots (complete k) p q).1
      (Normalized.roots (complete k) p q).2 :=
  (normalized k).agreement E p q

theorem distinct {f : Word 15 → ℤ} (hf : Pivots.Address 6 f)
    (p p' : Word 4) (q q' : Word (Signals.length k))
    (h : (spectrum (complete k) ((view k).carry f) p q).residue 256 =
         (spectrum (complete k) ((view k).carry f) p' q').residue 256) :
    p = p' ∧ q = q' := by
  obtain ⟨hs,hu,ho⟩ := (normalized k).read _ p p' q q' h
  exact Signals.separate k hf p p' q q' hs hu ho

end A57.Witness.Seed
