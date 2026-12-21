import A57.TwoLayer.Data
import Witness.Powers

/-!
# Finite bit masks and an exact integer transform
-/
set_option autoImplicit false
noncomputable section
namespace A57.Powers
open Finset Matrix
open scoped Classical

open A57.Witness Word TwoLayer
variable {n : ℕ}

def num : {n : ℕ} → Word n → ℕ
  | _, nil => 0
  | m+1, bit a x => (if a then 2^m else 0) + num x

def bits (h : ℕ) (x : Word n) : ℤ := if h.testBit (num x) then 1 else 0

theorem bits_bit (h : ℕ) (x : Word n) : Bit (bits h x) := by
  unfold bits Bit
  split <;> simp

def fast : {n : ℕ} → (Word n → ℤ) → Word n → ℤ
  | _, f, nil => f nil
  | _, f, bit a x => fast (fun u => f (bit false u)) x +
      sign a true * fast (fun u => f (bit true u)) x

theorem fast_eq (f : Word n → ℤ) (x : Word n) : fast f x = fourier f x := by
  induction x with
  | nil => simp [fast,fourier,sum_zero,char]
  | bit a u ih => rw [fast,Word.split,ih,ih]

/-- The shared board uses integer matrices. A mask gives a matrix by translation. -/
def frame (n : ℕ) : Frame (Word n) where
  basis := A57.Witness.walsh n
  origin := zero n
  fixed x y := by simp [A57.Witness.walsh,at_zero]

def table (f : Word n → ℤ) : Table (Word n) := fun x y => f (add x y)

theorem symmetric (f : Word n → ℤ) : Sym (table f) :=
  fun x y => congrArg f (Word.comm x y)

theorem reads (f : Word n → ℤ) : Reads (frame n) (table f) (fourier f) := by
  intro x u
  change (∑ y, (f (add x y):ℝ) * (Transform.scale n * (Word.char u y:ℝ))) =
    (Transform.scale n * (Word.char u x:ℝ)) * (fourier f u:ℝ)
  rw [← Equiv.sum_comp (Word.translate x) (fun y =>
    (f (add x y):ℝ) * (Transform.scale n * (Word.char u y:ℝ)))]
  simp only [fourier,Int.cast_sum,Int.cast_mul,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  change (f (add x (add x y)):ℝ) * (Transform.scale n * (Word.char u (add x y):ℝ)) = _
  rw [Word.cancel,Word.multiplicative,Int.cast_mul]
  ring

def low (n : ℕ) : ℤ := if n = 1 then 1 else 2^n-2

/-- A board with the prescribed size and constant-column eigenvalues. -/
def Ready (n : ℕ) : Prop :=
  ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X) (P : Board X),
    Fintype.card X = 2^n ∧ P.a P.F.origin + P.b P.F.origin = low n ∧ P.h P.F.origin = 1

def test (n a b c : ℕ) : Bool :=
  let F := fun u : Word n => fast (bits a) u
  let G := fun u : Word n => fast (bits b) u
  let D := fun u : Word n => fast (fun x => bits c x-bits a x) u
  let z := zero n
  decide (bits a z = 0 ∧ bits c z = 0 ∧ F z + G z = low n ∧ D z = 1 ∧
    (∀ u, G u % 2 = 1 ∧ D u % 2 = 1) ∧
    ∀ u v, key (F u) (G u) (D u) = key (F v) (G v) (D v) → u = v)

theorem direct {a b c : ℕ} (h : test n a b c = true) : Ready n := by
  simp only [test,decide_eq_true_eq,fast_eq] at h
  let d := fun x : Word n => bits c x-bits a x
  let P : Board (Word n) := {
    F := frame n
    f := table (bits a)
    g := table (bits b)
    d := table d
    binary := fun x y => ⟨bits_bit a _,bits_bit b _,by
      simpa [table,d] using bits_bit c (add x y)⟩
    loop := fun x => by simp [table,d,h.1,h.2.1]
    sym := ⟨symmetric _,symmetric _,symmetric _⟩
    a := fourier (bits a)
    b := fourier (bits b)
    h := fourier d
    action := ⟨reads _,reads _,reads _⟩
    odd := h.2.2.2.2.1
    unique := fun _ _ => h.2.2.2.2.2 _ _ }
  exact ⟨Word n,inferInstance,inferInstance,P,Word.card n,h.2.2.1,h.2.2.2.1⟩

theorem base1 : test 1 0 1 2 = true := by decide +kernel
theorem base2 : test 2 2 4 6 = true := by decide +kernel
theorem base3 : test 3 42 88 78 = true := by decide +kernel
theorem base4 : test 4 29964 5914 29138 = true := by decide +kernel
theorem base5 : test 5 789142978 161742372 727039244 = true := by decide +kernel

end A57.Powers
end
