import Witness.Channels
import Witness.DoubleCross

/-!
# The modified radicands at an arbitrary column
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset
namespace JointLift
variable {n b l t : ℕ}

open Signals Seed
variable {I : Type} [Fintype I] [DecidableEq I] {H : Hadamard I} {P : Pair n}

theorem controlled {x K y : ℤ} (hx : 2*|x| < K) (hy : 2*|y| < 2^n) :
    18*|x-K*y| < K*2^(n+4)+15 := by
  have hp : 0 < K := by linarith [abs_nonneg x]
  have h := abs_sub x (K*y)
  rw [abs_mul,abs_of_pos hp] at h
  have hh := mul_le_mul_of_nonneg_left (show 2*|y|+1 ≤ 2^n by omega) hp.le
  rw [pow_add]
  nlinarith [abs_nonneg x,abs_nonneg y]

namespace Channels
variable (R : Channels H P)

def L : ℤ := R.K * 2^(n+4) + 15

def center (H : Hadamard I) (p : Word 4) (q : Word n) (i : I) : Prop :=
  p = zero _ ∧ q = zero _ ∧ i = H.unit

open scoped Classical

def baseline (p : Word 4) (q : Word n) (i : I) : ℤ :=
  if center H p q i then R.K*2^(n+4) else 0

def roots (p : Word 4) (q : Word n) (i : I) : ℤ × ℤ :=
  if center H p q i then (R.L^2+81,R.L^2+9)
  else Seed.small (tag p) (R.values q i)

def localBlock (p : Word 4) (q : Word n) (i : I) (e : ℤ) : Block :=
  cross (freq (tag p)) (R.values q i) (R.baseline p q i) e

theorem agreement (h : Normalized P) (p : Word 4) (q : Word n) (i : I) (e : ℤ) :
    Compatible (R.localBlock p q i e) (R.roots p q i).1 (R.roots p q i).2 := by
  by_cases hz : center H p q i
  · obtain ⟨rfl,rfl,rfl⟩ := hz
    have hp : 0 < R.L := by have := R.pos; unfold L; positivity
    have hl : R.L % 8 = 7 := by
      unfold L
      rw [pow_add,mul_comm ((2:ℤ)^n),← mul_assoc]
      ring_nf
      omega
    simp only [localBlock,baseline,roots,center,and_self,↓reduceIte,R.unchanged,h.origin,tag]
    simpa only [L,add_sub_cancel_right] using compatible_big R.L e hp hl
  · simp only [localBlock,baseline,roots,hz,↓reduceIte]
    exact compatible_small _ _ (R.parity h.parity q i) _

theorem large (t : Tag) (q : Word n) (i : I) :
    (Seed.small t (R.values q i)).1 < R.L^2 + 81 := by
  have lt : ∀ x : ℤ, 18*|x| < R.L → 306*x^2 < R.L^2 := by
    intro x hx
    have hs := pow_lt_pow_left₀ hx (by positivity) (show 2 ≠ (0:ℕ) by decide)
    rw [mul_pow,sq_abs] at hs
    nlinarith [sq_nonneg x]
  have h₁ := lt (R.values q i).1 (controlled (R.small q).1 (R.capS i q))
  have h₂ := lt (R.values q i).2 (controlled (R.small q).2 (R.capT i q))
  cases t <;> simp only [Seed.small] <;> nlinarith [sq_nonneg (R.values q i).1,sq_nonneg (R.values q i).2]

theorem read (h : Normalized P) {p p' : Word 4} {q q' : Word n} {i j : I}
    (he : R.roots p q i = R.roots p' q' j) :
    unordered (P.val q) (P.val q') ∧
      (p = p' → ordered (P.val q) (P.val q') ∧ ordered (R.values q i) (R.values q' j)) := by
  unfold roots at he
  split at he <;> split at he
  · rename_i hx hy
    obtain ⟨rfl,rfl,rfl⟩ := hx
    obtain ⟨rfl,rfl,rfl⟩ := hy
    exact ⟨Or.inl ⟨rfl,rfl⟩,fun _ => ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩⟩
  · exact ((R.large (tag p') q' j).ne (congrArg Prod.fst he.symm)).elim
  · exact ((R.large (tag p) q i).ne (congrArg Prod.fst he)).elim
  · obtain ⟨hu,ho⟩ := recover_small _ _ _ _ (R.parity h.parity _ _) (R.parity h.parity _ _) he
    refine ⟨R.underlying hu,fun e => ?_⟩
    have ht := ho (congrArg tag e)
    exact ⟨R.original ht,ht⟩

end Channels

end JointLift
end A57.Witness
end
