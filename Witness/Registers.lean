import Witness.Packets

/-!
# The third word through the common within-part shift
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset
namespace JointLift
variable {n b l t : ℕ}

open Tiles
variable {I : Type} [Fintype I] [DecidableEq I] {H : Hadamard I}

/-- An internal shift can identify a word even when distinct columns
share that same word. The constant column has a different parity. -/
structure Register (P : Displacements n H) (w : I → Word b) : Prop where
  scale : ∀ u j, 256 ∣ P.offset u j
  read : ∀ u i j, P.offset u i = P.offset u j →
    i = j ∨ (i ≠ H.unit ∧ j ≠ H.unit ∧ w i = w j)

theorem registered (D : Placement H b t) (hd : 256 ∣ (H.q:ℤ) * 2) :
    Register (D.displacements 1) D.code := by
  let P := D.displacements 1
  let k : ℤ := (H.q:ℤ)*2
  have hn : k ≠ 0 := by have := H.positive; unfold k; positivity
  have info (u : Word (width 1 b+t)) :
      ∃ (x : ℤ) (A : Word b → ℤ), P.offset u H.unit = k * (2*x) ∧ Code A ∧
        ∀ i, i ≠ H.unit → ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ P.offset u i = k*(s*A (D.code i)) := by
    obtain ⟨x,hx⟩ := D.constant_sum (L := 1) (by decide) u
    obtain ⟨A,hA,ha⟩ := encode 1 b (parts _ _ u).2
    refine ⟨x,A,?_,hA,?_⟩
    · unfold P k
      rw [Displacements.offset,hx]
      ring
    · intro j hj
      refine ⟨char (parts _ _ u).1 (D.addr j),char_sign _ _,?_⟩
      unfold P k
      rw [Displacements.offset,Word.separate _ _ (D.digit 1 j hj),ha]
      ring
  have diff (u : Word (width 1 b+t)) (j : I) (hj : j ≠ H.unit) :
      P.offset u H.unit ≠ P.offset u j := by
    obtain ⟨x,A,hx,hA,ha⟩ := info u
    obtain ⟨s,hs,he⟩ := ha j hj
    rw [hx,he]
    intro eq
    have hh := mul_left_cancel₀ hn eq
    have := hA.odd (D.code j) (D.code j)
    rcases hs with rfl|rfl <;> norm_num at hh <;> omega
  constructor
  · intro u j
    obtain ⟨x,A,hx,_,ha⟩ := info u
    apply dvd_trans hd
    by_cases hj : j = H.unit
    · subst j
      exact ⟨_,hx⟩
    obtain ⟨s,_,hs⟩ := ha j hj
    exact ⟨_,hs⟩
  · intro u i j he
    by_cases hi : i = H.unit
    · subst i
      exact Or.inl (by_contra fun h => diff u j (Ne.symm h) he)
    by_cases hj : j = H.unit
    · subst j
      exact (diff u i hi he.symm).elim
    obtain ⟨_,A,_,hA,ha⟩ := info u
    obtain ⟨s,hs,hx⟩ := ha i hi
    obtain ⟨r,hr,hy⟩ := ha j hj
    change P.offset u i = P.offset u j at he
    rw [hx,hy] at he
    have hh := mul_left_cancel₀ hn he
    have := hA.odd (D.code i) (D.code j)
    refine Or.inr ⟨hi,hj,hA.unique ?_⟩
    rcases hs with rfl|rfl <;> rcases hr with rfl|rfl <;> norm_num at hh <;> omega

end JointLift
end A57.Witness
end
