import Witness.Tiles
import Witness.Multiplication

/-!
# Placing the signed sets at distinct unused addresses

The chosen column addresses are prefixes of the spatial words. All
columns use the same signed sets on the remaining coordinates. The
first calculation separates these two groups of coordinates.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Finset

namespace Word
variable {n t : ℕ}

def join : {t : ℕ} → Word t → Word n → Word (n+t)
  | _, nil, x => x
  | _, bit a y, x => bit a (join y x)

def parts (n : ℕ) : (t : ℕ) → Word (n+t) → Word t × Word n
  | 0, x => (nil,x)
  | t+1, bit a y => (bit a (parts n t y).1, (parts n t y).2)

@[simp] theorem parts_join (a : Word t) (x : Word n) :
    parts n t (join a x) = (a,x) := by
  induction a with
  | nil => rfl
  | bit b a ih => simp [join,parts,ih]

@[simp] theorem whole (x : Word (n+t)) :
    join (parts n t x).1 (parts n t x).2 = x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    cases x with
    | bit a x => simp [parts,join,ih]

def together (n t : ℕ) : Word t × Word n ≃ Word (n+t) where
  toFun p := join p.1 p.2
  invFun := parts n t
  left_inv _ := parts_join _ _
  right_inv := whole

@[simp] theorem parts_zero (n t : ℕ) :
    parts n t (zero (n+t)) = (zero t,zero n) := by
  induction t with
  | zero => rfl
  | succ t ih => simp [zero,parts,ih]

theorem char_join (u : Word (n+t)) (a : Word t) (x : Word n) :
    char u (join a x) = char (parts n t u).1 a * char (parts n t u).2 x := by
  induction a with
  | nil => simp [parts,join,char]
  | bit b a ih =>
    cases u with
    | bit c u => simp only [join,parts,char,ih,mul_assoc]

theorem char_sign (u x : Word n) : char u x = 1 ∨ char u x = -1 := by
  induction u with
  | nil => cases x; exact Or.inl rfl
  | bit c u ih =>
    cases x with
    | bit a x => cases c <;> cases a <;> rcases ih x with h|h <;> simp [char,sign,h]

theorem separate {f : Word (n+t) → ℤ} (a : Word t) (g : Word n → ℤ)
    (hf : ∀ y x, f (join y x) = if y = a then g x else 0) (u : Word (n+t)) :
    fourier f u = char (parts n t u).1 a * fourier g (parts n t u).2 := by
  rw [fourier,← Equiv.sum_comp (together n t) (fun x => char u x * f x),
    Fintype.sum_prod_type,sum_eq_single a]
  · rw [fourier,mul_sum]
    apply sum_congr rfl
    intro x _
    change char u (join a x) * f (join a x) = _
    rw [char_join,hf,if_pos rfl,mul_assoc]
  · intro y _ hy
    exact sum_eq_zero fun x _ => by
      change char u (join y x) * f (join y x) = _
      rw [hf,if_neg hy,mul_zero]
  · simp

end Word

open Word Tiles
variable {I : Type} [Fintype I] [DecidableEq I] {H : Hadamard I}
variable {L b t : ℕ}

structure Placement (H : Hadamard I) (b t : ℕ) where
  code : I → Word b
  addr : I ↪ Word t
  avoids : ∀ j, j ≠ H.unit → addr j ≠ zero t

namespace Placement
variable (D : Placement H b t)

def choose (a : Word t) : I := @Function.invFun I _ ⟨H.unit⟩ D.addr a

@[simp] theorem choose_addr (j : I) : D.choose (D.addr j) = j := by
  let : Nonempty I := ⟨H.unit⟩
  exact Function.leftInverse_invFun D.addr.injective j

def value (L : ℕ) (p : Word t × Word (width L b)) : ℤ :=
  mask L (D.code (D.choose p.1)) p.2

def label (L : ℕ) (p : Word t × Word (width L b)) : Option I :=
  if D.addr (D.choose p.1) = p.1 ∧ D.choose p.1 ≠ H.unit ∧ D.value L p ≠ 0 then
    some (D.choose p.1) else none

theorem used {p : Word t × Word (width L b)} (h : D.label L p ≠ none) :
    D.addr (D.choose p.1) = p.1 ∧ D.choose p.1 ≠ H.unit ∧ D.value L p ≠ 0 := by
  by_contra e
  simp [label,e] at h

def displacements (L : ℕ) : Displacements (width L b+t) H where
  which x := D.label L (parts _ _ x)
  origin := by
    rw [parts_zero]
    by_contra h
    obtain ⟨ha,hj,_⟩ := D.used h
    exact D.avoids _ hj ha
  proper x := by
    simp only [label]
    split
    · rename_i h
      exact fun he => h.2.1 (Option.some.inj he)
    · simp
  sign x := if D.value L (parts _ _ x) = 0 then 1 else D.value L (parts _ _ x)
  valid x := by
    have h : |D.value L (parts _ _ x)| = 0 ∨ |D.value L (parts _ _ x)| = 1 := small L _ _
    split
    · exact Or.inl rfl
    · simp only [abs_eq_zero,abs_eq (show (0:ℤ) ≤ 1 by decide)] at h
      tauto

theorem digit (L : ℕ) (j : I) (hj : j ≠ H.unit) (a : Word t) (x : Word (width L b)) :
    (D.displacements L).digit j (join a x) =
      if a = D.addr j then mask L (D.code j) x else 0 := by
  by_cases h : a = D.addr j
  · subst a
    by_cases hz : mask L (D.code j) x = 0 <;>
      simp [Displacements.digit,displacements,label,value,hj,hz]
  · simp only [Displacements.digit,displacements,parts_join,label,if_neg h]
    by_cases h₁ : D.addr (D.choose a) = a ∧ D.choose a ≠ H.unit ∧ D.value L (a,x) ≠ 0
    · have h₂ : D.choose a ≠ j := by
        intro he
        exact h (h₁.1.symm.trans (congrArg D.addr he))
      simp [h₁,hj,h₂]
    · simp [h₁]

theorem constant_digit (P : Displacements L H) (x : Word L) :
    P.digit H.unit x = ∑ j ∈ univ.erase H.unit, |P.digit j x| := by
  unfold Displacements.digit
  cases h : P.which x with
  | none => simp
  | some k =>
    have hk : k ≠ H.unit := by
      rintro rfl
      exact P.proper x h
    rw [sum_eq_single k]
    · rcases P.valid x with hs|hs <;> simp [hk,hs]
    · intro j hj he
      simp [(mem_erase.mp hj).1,Ne.symm he]
    · simp [hk]

theorem constant_sum (hL : 1 ≤ L) (u : Word (width L b+t)) :
    2^(L+1) ∣ fourier ((D.displacements L).digit H.unit) u := by
  let P := D.displacements L
  have he : fourier (P.digit H.unit) u =
      ∑ j ∈ univ.erase H.unit, fourier (fun x => |P.digit j x|) u := by
    simp only [fourier,constant_digit,mul_sum]
    rw [sum_comm]
  rw [he]
  apply dvd_sum
  intro j hj
  have h : j ≠ H.unit := (mem_erase.mp hj).1
  have hh (a : Word t) (x : Word (width L b)) :
      |P.digit j (join a x)| = if a = D.addr j then |mask L (D.code j) x| else 0 := by
    rw [D.digit L j h]
    split <;> simp
  rw [Word.separate (D.addr j) (fun x => |mask L (D.code j) x|) hh]
  exact dvd_mul_of_dvd_right (even_sum hL _ _) _

def encoded (hc : Function.Injective D.code) {p : ℤ} (hL : 1 ≤ L) (hp : p ∣ (H.q : ℤ) * 2^L) :
    Encoded (D.displacements L) p where
  factor := H.q * 2^L
  nonzero := by
    have := H.positive
    positivity
  multiple := hp
  even u := by
    obtain ⟨x,hx⟩ := D.constant_sum hL u
    refine ⟨x,?_⟩
    rw [Displacements.offset,hx,pow_succ]
    ring
  expand u := by
    obtain ⟨A,hA,ha⟩ := encode L b (parts _ _ u).2
    refine ⟨A ∘ D.code,fun i j => hA.odd _ _,hA.unique.comp hc,?_⟩
    intro j hj
    refine ⟨char (parts _ _ u).1 (D.addr j),char_sign _ _,?_⟩
    rw [Displacements.offset,Word.separate _ _ (D.digit L j hj),ha,Function.comp_apply]
    ring

theorem clear (B : Base (width L b+t))
    (empty : ∀ j, j ≠ H.unit → ∀ x i, B.raw (join (D.addr j) x) i i = 0) :
    B.clear (D.displacements L) := by
  intro x h i
  have ht : D.label L (parts _ _ x) ≠ none := h
  obtain ⟨ha,hj,_⟩ := D.used ht
  have e := empty _ hj (parts (width L b) t x).2 i
  rw [ha,whole] at e
  exact e

end Placement
end A57.Witness
end
