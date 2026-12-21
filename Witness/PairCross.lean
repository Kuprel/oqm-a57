import Witness.PairRoots
import Witness.Crossings

/-!
# Four binary connections with the prescribed pair of signals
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

open scoped Classical

theorem merge {x y : Word n → ℤ} (A : Link G R.modulus x) (B : Link G R.modulus y)
    {f g : Word 4 → ℤ} {s : ℤ} (h : Stencil.Legal f g s) :
    ∃ C : Band G.matrix (n+4), ∀ p q i, C.value (join p q) i =
      2*(R.baseline p q i + fourier f p * A.val q i + s * fourier g p * B.val q i) := by
  refine ⟨(A.network.combine B.network f g s h).band,?_⟩
  intro p q i
  have he : join p q = zero (n+4) ∧ i = G.unit ↔ Channels.center G.matrix p q i := by
    constructor
    · rintro ⟨e,hi⟩
      have eq := congrArg (parts n 4) e
      simp only [parts_join,parts_zero,Prod.mk.injEq] at eq
      exact ⟨eq.1,eq.2,hi⟩
    · rintro ⟨rfl,rfl,rfl⟩
      exact ⟨join_zero _ _,rfl⟩
  have eq : (G.volume univ:ℤ)/2 = 2 * R.scale := by
    have := G.divides univ_nonempty
    unfold scale
    omega
  rw [Stencil.spectrum]
  simp only [Stencil.combine,he,baseline,sum_mix,A.transform,B.transform,eq]
  split <;> ring

theorem first (s : ℤ) (hs : |s| = 1) :
    ∃ B : Band G.matrix (n+4), ∀ p q i, B.value (join p q) i =
      2*(R.baseline p q i + (freq (tag p)).x * (R.values q i).1 +
         s * (freq (tag p)).u * (R.values q i).2) := by
  have hf : Stencil.Legal (fun p => (data (tag p)).x) (fun p => (data (tag p)).u) s := by
    intro p
    simp only
    cases tag p <;> simp [data,hs]
  obtain ⟨B,hB⟩ := R.merge R.S R.T hf
  refine ⟨B,fun p q i => ?_⟩
  rw [← table]
  exact hB p q i

theorem second (s : ℤ) (hs : |s| = 1) :
    ∃ B : Band G.matrix (n+4), ∀ p q i, B.value (join p q) i =
      2*(R.baseline p q i + (freq (tag p)).y * (R.values q i).2 +
         s * (freq (tag p)).v * (R.values q i).1) := by
  have hf : Stencil.Legal (fun p => (data (tag p)).y) (fun p => (data (tag p)).v) s := by
    intro p
    simp only
    cases tag p <;> simp [data,hs]
  obtain ⟨B,hB⟩ := R.merge R.T R.S hf
  refine ⟨B,fun p q i => ?_⟩
  rw [← table]
  exact hB p q i

theorem crossings :
    ∃ A : Crossings G.matrix (n+4), ∀ p q i e,
      A.block (join p q) i e = twice (R.localBlock p q i e) := by
  obtain ⟨a,ha⟩ := R.first 1 (by decide)
  obtain ⟨b,hb⟩ := R.second 1 (by decide)
  obtain ⟨c,hc⟩ := R.second (-1) (by decide)
  obtain ⟨d,hd⟩ := R.first (-1) (by decide)
  refine ⟨⟨a,b,c,d⟩,fun p q i e => ?_⟩
  simp only [Crossings.block,ha,hb,hc,hd,twice,localBlock,cross,Block.mk.injEq]
  simp [sub_eq_add_neg]

end Pairing

end Many
end A57.Witness
end
