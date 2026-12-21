import Witness.Links

/-!
# Radicands of the lifted blocks
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset JointLift
namespace Many
variable {r u g m n b t : ℕ}

variable {K : Type} [Fintype K] [DecidableEq K]

open Signals Seed
namespace Pairing
variable [Nonempty K] {G : Grid K} {P : Pair n} (R : Pairing G P)

def scale (_ : Pairing G P) := (G.volume univ:ℤ)/4

theorem pos : 0 < R.scale := by
  have := G.divides univ_nonempty
  have := G.volume_pos univ
  unfold scale
  omega

def values (q : Word n) (i : G.Label) := (R.S.val q i,R.T.val q i)

theorem unchanged (q : Word n) : R.values q G.matrix.unit = P.val q := by
  change R.values q G.unit = P.val q
  simp [values,R.S.fixed,R.T.fixed]

theorem parity (hp : P.Odd) (q : Word n) (i : G.Label) : odd (R.values q i) :=
  ⟨R.S.parity R.even q i (hp q).1,R.T.parity R.even q i (hp q).2⟩

theorem original {q u : Word n} {i j : G.Label} (he : ordered (R.values q i) (R.values u j)) :
    ordered (P.val q) (P.val u) :=
  ⟨R.S.recover R.S he.1,R.T.recover R.T he.2⟩

theorem underlying {q u : Word n} {i j : G.Label} (he : unordered (R.values q i) (R.values u j)) :
    unordered (P.val q) (P.val u) := by
  rcases he with he|he
  · exact Or.inl (R.original he)
  · exact Or.inr ⟨R.S.recover R.T he.1,R.T.recover R.S he.2⟩

def L : ℤ := R.scale * 2^(n+4) + 15


open scoped Classical

def baseline (p : Word 4) (q : Word n) (i : G.Label) : ℤ :=
  if Channels.center G.matrix p q i then R.scale*2^(n+4) else 0

def roots (p : Word 4) (q : Word n) (i : G.Label) : ℤ × ℤ :=
  if Channels.center G.matrix p q i then (R.L^2+81,R.L^2+9)
  else Seed.small (tag p) (R.values q i)

def localBlock (p : Word 4) (q : Word n) (i : G.Label) (e : ℤ) : Block :=
  cross (freq (tag p)) (R.values q i) (R.baseline p q i) e

theorem agreement (h : Normalized P) (p : Word 4) (q : Word n) (i : G.Label) (e : ℤ) :
    Compatible (R.localBlock p q i e) (R.roots p q i).1 (R.roots p q i).2 := by
  by_cases hz : Channels.center G.matrix p q i
  · obtain ⟨rfl,rfl,rfl⟩ := hz
    have hp : 0 < R.L := by have := R.pos; unfold L; positivity
    have hl : R.L % 8 = 7 := by
      unfold L
      rw [pow_add,mul_comm ((2:ℤ)^n),← mul_assoc]
      ring_nf
      omega
    simp only [localBlock,baseline,roots,Channels.center,and_self,↓reduceIte,R.unchanged,h.origin,tag]
    simpa only [L,add_sub_cancel_right] using compatible_big R.L e hp hl
  · simp only [localBlock,baseline,roots,hz,↓reduceIte]
    exact compatible_small _ _ (R.parity h.parity q i) _

theorem large (t : Tag) (q : Word n) (i : G.Label) :
    (Seed.small t (R.values q i)).1 < R.L^2 + 81 := by
  have lt : ∀ x : ℤ, 18*|x| < R.L → 306*x^2 < R.L^2 := by
    intro x hx
    have hs := pow_lt_pow_left₀ hx (by positivity) (show 2 ≠ (0:ℕ) by decide)
    rw [mul_pow,sq_abs] at hs
    nlinarith [sq_nonneg x]
  have h₁ := lt (R.values q i).1 (R.S.bound q i)
  have h₂ := lt (R.values q i).2 (R.T.bound q i)
  cases t <;> simp only [Seed.small] <;> nlinarith [sq_nonneg (R.values q i).1,sq_nonneg (R.values q i).2]

theorem read (h : Normalized P) {p p' : Word 4} {q q' : Word n} {i j : G.Label}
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

end Pairing

end Many
end A57.Witness
end
