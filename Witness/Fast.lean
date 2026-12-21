import Init

/-!
# The finite calculation

This file and the numerical certificate import only Lean's prelude.
The mathematical interpretation is proved in Packed and Certificate.
The disjointness test accepts any tag function. Its specification does
not rely on a table being correct, only on a nonzero computation.
-/
set_option autoImplicit false
namespace A57.Witness
def base (m : Nat) : Nat := 1 <<< (17 * 2^m)
def ones : Nat → Nat
  | 0 => 1
  | m+1 => ones m + ones m * base m

def fft : Nat → Nat → Nat
  | 0, u => 1 + u%2
  | m+1, u =>
    let k := 1 <<< (2^m)
    let x := fft m (u % k)
    let y := fft m (u / k)
    let z := x + (2^(m+1) * ones m) - y
    x + y + z * base m

structure Block where
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int

namespace Block
variable (B : Block)

def mass : Nat := B.a.natAbs^2 + B.b.natAbs^2 + B.c.natAbs^2 + B.d.natAbs^2
def area : Nat := (B.a*B.d - B.b*B.c).natAbs
abbrev Key := Int × Nat × Nat
def key : Key := (B.e, B.mass, B.area)

def Good : Prop :=
  B.b^2-B.c^2 = 3*(B.a^2-B.d^2) ∧ B.a^2 ≠ B.d^2 ∧
  (B.mass + 2*B.area) % 16 = 8 ∧ (B.mass - 2*B.area) % 16 = 8 ∧
  (B.mass^2 - 4*B.area^2) % 512 = 320

instance : Decidable B.Good := by unfold Good; infer_instance

end Block

def combine (x y : Nat) : Nat :=
  if x ≠ 0 ∧ y ≠ 0 ∧ x &&& y = 0 then x ||| y else 0

def leaf (tag : Block.Key → Nat) (B : Block) :=
  if B.Good then 1 <<< tag B.key else 0

def readBlock (a b c d e : Int) : Block :=
  ⟨a-32768,b-32768,c-32768,d-32768,e-32768⟩

def inspect (tag : Block.Key → Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat
  | 0,a,b,c,d,e => leaf tag (readBlock a b c d e)
  | m+1,a,b,c,d,e =>
    let k := base m
    combine (inspect tag m (a%k) (b%k) (c%k) (d%k) (e%k))
      (inspect tag m (a/k) (b/k) (c/k) (d/k) (e/k))

structure Masks where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat

namespace Masks
variable (m : Masks)

def verify (t : Block.Key → Nat) :=
  inspect t 15 (fft 15 m.a) (fft 15 m.b) (fft 15 m.c) (fft 15 m.d) (fft 15 m.e)

def transform : Masks :=
  ⟨fft 15 m.a, fft 15 m.b, fft 15 m.c, fft 15 m.d, fft 15 m.e⟩

def run (t : Block.Key → Nat) (n : Nat) :=
  inspect t n m.a m.b m.c m.d m.e

def lo (n : Nat) : Masks :=
  ⟨m.a % base n, m.b % base n, m.c % base n, m.d % base n, m.e % base n⟩

def hi (n : Nat) : Masks :=
  ⟨m.a / base n, m.b / base n, m.c / base n, m.d / base n, m.e / base n⟩

theorem join (t : Block.Key → Nat) (n : Nat) {x y : Nat}
    (l : (m.lo n).run t n = x) (r : (m.hi n).run t n = y) :
    m.run t (n+1) = combine x y := by
  subst x y
  rfl

end Masks
end A57.Witness
