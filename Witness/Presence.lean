import Witness.Tiles

/-!
# Reading a word from selected values of a fixed bent sign
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset
namespace JointLift
variable {n b l t : ℕ}

open Tiles

/-- A high bit selects an entire 10 cylinder. The prefix 00 retains the
old set. Every word contains the zero displacement. -/
abbrev span (l : ℕ) := 2*(l+2)

def portion : {l : ℕ} → Word l → Word (span l) → ℤ
  | _, nil => fun x => if x = zero _ then 1 else 0
  | l+1, bit a z => @stack (span l+1) (pad (portion z))
      (pad (if a then bent (l+2) else fun _ => 0))

theorem selected (z : Word l) (x : Word (span l)) :
    portion z x = 0 ∨ portion z x = bent (l+2) x := by
  induction z with
  | nil =>
    by_cases hx : x = zero _
    · subst x
      right
      decide
    · simp [portion,hx]
  | @bit l a z ih =>
    change Word (span l+1+1) at x
    cases x
    rename_i c x
    cases x
    rename_i d x
    cases c
    · cases d
      · exact ih x
      · exact Or.inl rfl
    · cases d
      · cases a
        · exact Or.inl rfl
        · exact Or.inr rfl
      · exact Or.inl rfl

def put (A : Word l → ℤ) (s : ℤ) : Word (l+1) → ℤ
  | bit a x => A x + if a then 4*2^l*s else 0

theorem put_code {A : Word l → ℤ} (h : Code A) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    Code (put A s) := by
  constructor
  · intro x y
    cases x with
    | bit a x =>
      cases y with
      | bit c y =>
        have := h.odd x y
        cases a <;> cases c <;> rcases hs with rfl|rfl <;> simp [put] <;> omega
  · intro x y he
    cases x with
    | bit a x =>
      cases y with
      | bit c y =>
        have hf := h.diameter x y
        have hg := h.diameter y x
        have hh : a = c := by
          cases a <;> cases c <;> rcases hs with rfl|rfl <;> simp [put] at he ⊢ <;> omega
        subst c
        simp only [put,add_left_inj] at he
        rw [h.unique he]
  · intro x y
    cases x with
    | bit a x =>
      cases y with
      | bit c y =>
        have hf := h.diameter x y
        have hg := h.diameter y x
        cases a <;> cases c <;> rcases hs with rfl|rfl <;>
          simp [put,pow_succ] <;> omega

theorem presence (u : Word (span l)) :
    ∃ A : Word l → ℤ, Code A ∧ A (zero _) = 1 ∧ ∀ z, fourier (portion z) u = A z := by
  induction l with
  | zero =>
    refine ⟨fun _ => 1,⟨fun _ _ => by decide,?_,fun _ _ => by decide⟩,rfl,?_⟩
    · intro x y _
      cases x
      cases y
      rfl
    · intro z
      cases z
      simp [portion,fourier,mul_ite,Word.symmetric u]
  | succ l ih =>
    change Word (span l+1+1) at u
    cases u
    rename_i a u
    cases u
    rename_i d u
    obtain ⟨A,hA,h0,ha⟩ := ih u
    obtain ⟨η,he,hs⟩ := bent_sum (l+2) u
    have he' : sign a true * η = 1 ∨ sign a true * η = -1 := by
      cases a <;> rcases he with rfl|rfl <;> decide
    refine ⟨_,put_code hA he',by simp [put,zero,h0],?_⟩
    intro z
    cases z with
    | bit c z =>
      change fourier (stack (pad (portion z))
        (pad (if c then bent (l+2) else fun _ => 0))) (bit a (bit d u)) = _
      rw [stack_sum,pad_sum,pad_sum,ha]
      cases c <;> simp [put,hs,pow_add]
      ring

theorem magnitude (u : Word (span l)) (z : Word l) :
    |fourier (portion z) u| ≤ 4*2^l := by
  obtain ⟨A,hA,h0,he⟩ := presence u
  rw [he,abs_le]
  have := hA.diameter z (zero _)
  have := hA.diameter (zero _) z
  omega

theorem decode (u : Word (span l)) {z w : Word l}
    (he : |fourier (portion z) u| = |fourier (portion w) u|) : z = w := by
  obtain ⟨A,hA,_,ha⟩ := presence u
  rw [ha,ha,abs_eq_abs] at he
  apply hA.unique
  have := hA.odd z w
  omega

end JointLift
end A57.Witness
end
