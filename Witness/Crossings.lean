import Witness.Selectors

/-!
# All four binary connection types and their local block
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset
namespace JointLift
variable {n b l t : ℕ}

open Signals Seed
variable {I : Type} [Fintype I] [DecidableEq I] {H : Hadamard I} {P : Pair n}

structure Crossings (H : Hadamard I) (n : ℕ) where
  a : Band H n
  b : Band H n
  c : Band H n
  d : Band H n

namespace Crossings
variable (A : Crossings H n)

def block (u : Word n) (i : I) (e : ℤ) : Block :=
  ⟨A.a.value u i,A.b.value u i,A.c.value u i,A.d.value u i,e⟩

def move (e : Word t ≃ Word n) : Crossings H t :=
  ⟨A.a.move e,A.b.move e,A.c.move e,A.d.move e⟩

theorem moved (e : Word t ≃ Word n) (he : ∀ u x, char (e u) (e x) = char u x)
    (u : Word t) (i : I) (z : ℤ) : (A.move e).block u i z = A.block (e u) i z := by
  simp only [block,move,Band.moved _ e he]

end Crossings
namespace Channels
variable (R : Channels H P)

theorem first (s : ℤ) (hs : |s| = 1) :
    ∃ B : Band H (n+4), ∀ p q i, B.value (join p q) i =
      2*(R.baseline p q i + (freq (tag p)).x * (R.values q i).1 +
         s * (freq (tag p)).u * (R.values q i).2) := by
  have hf (p : Word 4) : (data (tag p)).x = 0 ∨ (data (tag p)).u = 0 := by
    cases tag p <;> decide
  obtain ⟨B,hB⟩ := materialize R.size _ _ hf P.S P.T R.left R.right R.omitS R.omitT
    (fun q => (P.val q).1) (fun q => (P.val q).2) (fun q => (P.sum q).1) (fun q => (P.sum q).2)
    s (fun z => (signs P hs z).1)
  refine ⟨B,fun p q i => ?_⟩
  rw [← table]
  exact hB p q i

theorem second (s : ℤ) (hs : |s| = 1) :
    ∃ B : Band H (n+4), ∀ p q i, B.value (join p q) i =
      2*(R.baseline p q i + (freq (tag p)).y * (R.values q i).2 +
         s * (freq (tag p)).v * (R.values q i).1) := by
  have hf (p : Word 4) : (data (tag p)).y = 0 ∨ (data (tag p)).v = 0 := by
    cases tag p <;> decide
  obtain ⟨B,hB⟩ := materialize R.size _ _ hf P.T P.S R.right R.left R.omitT R.omitS
    (fun q => (P.val q).2) (fun q => (P.val q).1) (fun q => (P.sum q).2) (fun q => (P.sum q).1)
    s (fun z => (signs P hs z).2)
  refine ⟨B,fun p q i => ?_⟩
  rw [← table]
  exact hB p q i

theorem crossings :
    ∃ A : Crossings H (n+4), ∀ p q i e,
      A.block (join p q) i e = twice (R.localBlock p q i e) := by
  obtain ⟨a,ha⟩ := R.first 1 (by decide)
  obtain ⟨b,hb⟩ := R.second 1 (by decide)
  obtain ⟨c,hc⟩ := R.second (-1) (by decide)
  obtain ⟨d,hd⟩ := R.first (-1) (by decide)
  refine ⟨⟨a,b,c,d⟩,fun p q i e => ?_⟩
  simp only [Crossings.block,ha,hb,hc,hd,twice,localBlock,cross,Block.mk.injEq]
  simp [sub_eq_add_neg]

end Channels

end JointLift
end A57.Witness
end
