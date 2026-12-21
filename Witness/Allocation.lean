import Witness.Fibers

/-!
# Distributing each sign among the nonconstant Hadamard columns
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset
namespace JointLift
variable {n b l t : ℕ}

open Tiles Signals
variable {I : Type} [Fintype I] [DecidableEq I] {H : Hadamard I}

def track (f : Word n → ℤ) (J : Word n → I) (i : I) (x : Word n) : ℤ :=
  if J x = i then f x else 0

def weight (f : Word n → ℤ) (J : Word n → I) (i : I) (q : Word n) : ℤ :=
  fourier (track f J i) q

theorem total (f : Word n → ℤ) (J : Word n → I) (q : Word n) :
    ∑ i, weight f J i q = fourier f q := by
  unfold weight fourier
  rw [sum_comm]
  simp [track,mul_ite]

omit [Fintype I] in
theorem omitted (f : Word n → ℤ) {J : Word n → I} {i : I}
    (h : ∀ x, J x ≠ i) (q : Word n) : weight f J i q = 0 := by
  simp [weight,fourier,track,h]

/-- The unused points for each channel all go to one specified column.
The constant column never receives a point. -/
structure Allocation (H : Hadamard I) (n : ℕ) where
  addr : I ↪ Word n
  avoids : ∀ j, j ≠ H.unit → addr j ≠ zero n
  spill : I
  proper : spill ≠ H.unit

namespace Allocation
variable (D : Allocation H n)

def choose (z : Word n) : I := @Function.invFun I _ ⟨H.unit⟩ D.addr z

@[simp] theorem found (j : I) : D.choose (D.addr j) = j := by
  let : Nonempty I := ⟨H.unit⟩
  exact Function.leftInverse_invFun D.addr.injective j

def assign (w : I → Word l) (x : Word (n+span l)) : I :=
  let z := (parts n (span l) x).2
  let j := D.choose z
  if D.addr j = z ∧ j ≠ H.unit ∧ portion (w j) (parts n (span l) x).1 ≠ 0 then j
  else D.spill

theorem avoids_unit (w : I → Word l) (x : Word (n+span l)) : D.assign w x ≠ H.unit := by
  simp only [assign]
  split
  · exact ‹_ ∧ _ ∧ _›.2.1
  · exact D.proper

theorem tracked (w : I → Word l) (j : I) (hj : j ≠ H.unit) (hs : j ≠ D.spill)
    (f : Word (n+span l) → ℤ) (x : Word (span l)) (z : Word n) :
    track f (D.assign w) j (join x z) =
      if z = D.addr j ∧ portion (w j) x ≠ 0 then f (join x z) else 0 := by
  by_cases h : z = D.addr j
  · subst z
    by_cases h₀ : portion (w j) x = 0 <;> simp [track,assign,hj,Ne.symm hs,h₀]
  · simp only [track,assign,parts_join,h,false_and,↓reduceIte]
    split
    · rename_i he
      have hh : D.choose z ≠ j := by
        intro e
        exact h (he.1.symm.trans (congrArg D.addr e))
      simp [hh]
    · simp [Ne.symm hs]

theorem absolute (w : I → Word l) (j : I) (hj : j ≠ H.unit) (hs : j ≠ D.spill)
    {f : Word (n+span l) → ℤ} (h : Fiber n (l+2) f) (q : Word (n+span l)) :
    |weight f (D.assign w) j q| = |fourier (portion (w j)) (parts n (span l) q).1| := by
  obtain ⟨a,ha,hf⟩ := h _ (D.avoids j hj)
  let u := (parts n (span l) q).1
  let v := (parts n (span l) q).2
  have e : weight f (D.assign w) j q =
      (char v (D.addr j) * a) * fourier (portion (w j)) u := by
    rw [weight,fourier,← Equiv.sum_comp (together n (span l)) (fun x =>
      char q x * track f (D.assign w) j x),Fintype.sum_prod_type,fourier,mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_eq_single (D.addr j)]
    · change char q (join x (D.addr j)) * track _ _ _ (join x (D.addr j)) = _
      rw [char_join,D.tracked w j hj hs]
      by_cases hx : portion (w j) x = 0
      · simp [hx]
      · rw [if_pos ⟨rfl,hx⟩,hf,(selected _ _).resolve_left hx]
        unfold u v
        ring
    · intro z _ hz
      change char q (join x z) * track _ _ _ (join x z) = 0
      rw [D.tracked w j hj hs,if_neg (fun he => hz he.1),mul_zero]
    · simp
  rw [e,abs_mul,abs_mul,ha]
  rcases char_sign v (D.addr j) with hh|hh <;> simp [hh,u]

end Allocation

end JointLift
end A57.Witness
end
