import Witness.Pivots
import Witness.Placement

/-!
# A binary set transported through a linear injection

Only the character identity is needed. In particular, inserting zero
coordinates and repeating a coordinate both preserve the transform rule.
-/
set_option autoImplicit false
namespace A57.Witness
open Word Finset
variable {m n : ℕ}

structure Slice (m n : ℕ) where
  place : Word m → Word n
  read : Word n → Word m
  inj : Function.Injective place
  origin : place (zero m) = zero n
  dual : ∀ u x, char u (place x) = char (read u) x

namespace Slice
variable (D : Slice m n)

def carry (f : Word m → ℤ) (x : Word n) :=
  ∑ y, if D.place y = x then f y else 0

theorem at_place (f : Word m → ℤ) (x : Word m) : D.carry f (D.place x) = f x := by
  simp [carry,D.inj.eq_iff]

theorem outside (f : Word m → ℤ) (x : Word n) (h : ∀ y, D.place y ≠ x) :
    D.carry f x = 0 := by
  simp [carry,h]

theorem binary {f : Word m → ℤ} (h : Pivots.Binary f) : Pivots.Binary (D.carry f) := by
  intro x
  by_cases he : ∃ y, D.place y = x
  · obtain ⟨y,rfl⟩ := he
    rw [D.at_place]
    exact h _
  · exact Or.inl (D.outside f x (not_exists.mp he))

theorem at_zero (f : Word m → ℤ) : D.carry f (zero n) = f (zero m) := by
  rw [← D.origin,D.at_place]

theorem transform (f : Word m → ℤ) (u : Word n) :
    fourier (D.carry f) u = fourier f (D.read u) := by
  simp only [fourier,carry,mul_sum]
  rw [sum_comm]
  simp [mul_ite,D.dual]

/-- Adjoin the same leading bits to the small and large spaces. -/
def prepend (t : ℕ) : Slice (m+t) (n+t) where
  place x := join (parts m t x).1 (D.place (parts m t x).2)
  read u := join (parts n t u).1 (D.read (parts n t u).2)
  inj := by
    intro x y he
    have e := congrArg (parts n t) he
    simp only [parts_join,Prod.mk.injEq,D.inj.eq_iff] at e
    rw [← whole (n := m) (t := t) x,e.1,e.2,whole]
  origin := by
    simp only [parts_zero,D.origin]
    have e := whole (zero (n+t)) (n := n) (t := t)
    simpa only [parts_zero] using e
  dual u x := by
    rw [char_join,D.dual,Word.symmetric (join _ _),char_join,
      Word.symmetric (parts m t x).1,Word.symmetric (parts m t x).2]

end Slice
end A57.Witness
