import Witness.Hadamard

/-!
# Signed sets of displacements

One optional column label per displacement enforces disjointness.
The integer offset is computed from the selected signs by the ordinary
Walsh sum, including the constant column.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Matrix Finset
variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {H : Hadamard I}

structure Displacements (n : ℕ) (H : Hadamard I) where
  which : Word n → Option I
  origin : which (Word.zero n) = none
  proper : ∀ x, which x ≠ some H.unit
  sign : Word n → ℤ
  valid : ∀ x, sign x = 1 ∨ sign x = -1

namespace Displacements
variable (P : Displacements n H)

def extra (x : Word n) : Matrix I I ℝ :=
  match P.which x with
  | none => 0
  | some k => H.edge k (P.sign x)

def digit (j : I) (x : Word n) : ℤ :=
  match P.which x with
  | none => 0
  | some k => if j = H.unit then 1 else if k = j then P.sign x else 0

def offset (u : Word n) (j : I) : ℤ := H.q * Word.fourier (P.digit j) u

theorem binary (x : Word n) (i j : I) : P.extra x i j = 0 ∨ P.extra x i j = 1 := by
  unfold extra
  cases P.which x with
  | none => exact Or.inl rfl
  | some k => exact H.binary i j k _ (P.valid _)

theorem symmetric (x : Word n) (i j : I) : P.extra x i j = P.extra x j i := by
  unfold extra
  cases P.which x with
  | none => rfl
  | some k => exact H.symmetric i j k _

theorem action (x : Word n) (i j : I) :
    (∑ l, P.extra x i l * H.standard.U l j) =
      H.standard.U i j * H.q * (P.digit j x : ℝ) := by
  unfold extra digit
  cases e : P.which x with
  | none => simp
  | some k =>
    have hk : k ≠ H.unit := by
      rintro rfl
      exact P.proper x e
    exact H.action i j k _ hk

theorem sum_char (f : Word n → ℤ) (x u : Word n) :
    (∑ y, (f (Word.add x y):ℝ) * Word.char u y) =
      (Word.char u x : ℝ) * Word.fourier f u := by
  rw [← Equiv.sum_comp (Word.translate x) (fun y =>
    (f (Word.add x y):ℝ) * Word.char u y),Word.fourier,Int.cast_sum,mul_sum]
  apply sum_congr rfl
  intro y _
  change (f (Word.add x (Word.add x y)):ℝ) * Word.char u (Word.add x y) = _
  rw [Word.cancel,Word.multiplicative,Int.cast_mul,Int.cast_mul]
  ring

theorem eigen (x u : Word n) (i j : I) :
    (∑ y, ∑ l, P.extra (Word.add x y) i l * (H.standard.walsh n).U (y,l) (u,j)) =
      (H.standard.walsh n).U (x,i) (u,j) * P.offset u j := by
  have he (y : Word n) :
      (∑ l, P.extra (Word.add x y) i l * (H.standard.walsh n).U (y,l) (u,j)) =
      (Transform.scale n * H.standard.U i j * H.q) *
        ((P.digit j (Word.add x y):ℝ) * Word.char u y) := by
    trans (Transform.scale n * (Word.char u y : ℝ)) *
      ∑ l, P.extra (Word.add x y) i l * H.standard.U l j
    · rw [mul_sum]
      exact sum_congr rfl fun l _ => by simp only [Flat.walsh,of_apply]; ring
    · rw [P.action]; ring
  simp only [he,← mul_sum,sum_char]
  simp only [Flat.walsh,of_apply,offset,Int.cast_mul,Int.cast_natCast]
  ring

end Displacements
end A57.Witness
end
