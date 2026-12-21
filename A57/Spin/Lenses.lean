import A57.Spin.Seeds
import Witness.Regions

/-!
# Grouping the Walsh coordinates into equal pieces
-/
set_option autoImplicit false
noncomputable section
namespace A57.Spin
open Finset Matrix
open scoped Classical

open A57.Witness A57.Witness.Double A57.Witness.Word
variable {l n m d g a b : ℕ}

/-- One chosen set of coordinates and the complementary coordinates. -/
structure Lens (n a : ℕ) where
  rest : ℕ
  width : n = rest + a
  e : Word n ≃ Word a × Word rest
  origin : e (zero n) = (zero a,zero rest)
  iso : ∀ x y, char x y = char (e x).1 (e y).1 * char (e x).2 (e y).2

namespace Lens

def here {r : ℕ} (he : n=r+a) : Lens n a :=
  ⟨r,he,cut he,cut_zero _,cut_char _⟩

def front (h : a ≤ n) : Lens n a := here (Nat.sub_add_cancel h).symm

def view (E : Lens n a) (x : Word n) := (E.e x).1

@[simp] theorem view_zero (E : Lens n a) : E.view (zero n) = zero a := by
  rw [view,E.origin]

def compose (E : Lens n a) (F : Lens a b) : Lens n b where
  rest := E.rest + F.rest
  width := by have := E.width; have := F.width; omega
  e := (E.e.trans ((F.e.prodCongr (Equiv.refl _)).trans
    ((Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr (together E.rest F.rest)))))
  origin := by
    change ((F.e (E.e (zero n)).1).1,join (F.e (E.e (zero n)).1).2 (E.e (zero n)).2) = _
    simp only [E.origin,F.origin]
    have he := whole (zero (E.rest+F.rest)) (n := E.rest) (t := F.rest)
    rw [parts_zero] at he
    rw [he]
  iso x y := by
    rw [E.iso,F.iso]
    change _ = char (F.e (E.e x).1).1 (F.e (E.e y).1).1 *
      char (join (F.e (E.e x).1).2 (E.e x).2) (join (F.e (E.e y).1).2 (E.e y).2)
    rw [char_join,parts_join,mul_assoc]

@[simp] theorem compose_view (E : Lens n a) (F : Lens a b) (x : Word n) :
    (E.compose F).view x = F.view (E.view x) := rfl

def back {r : ℕ} (he : n=r+a) : Lens n r where
  rest := a
  width := by omega
  e := (cut he).trans (Equiv.prodComm _ _)
  origin := by simp
  iso x y := by
    rw [cut_char he x y,mul_comm]
    rfl

theorem exists_set (m a n : ℕ) (h : n=m*a) :
    ∃ F : Fin m → Lens n a, Function.Injective fun x => fun j => (F j).view x := by
  induction m generalizing n with
  | zero =>
    obtain rfl : n = 0 := by omega
    refine ⟨Fin.elim0,fun x y _ => ?_⟩
    cases x; cases y; rfl
  | succ m ih =>
    rw [Nat.succ_mul] at h
    obtain ⟨F,hF⟩ := ih (m*a) rfl
    let E := here h
    let D := back h
    let J : Fin (m+1) → Lens n a := Fin.cases E (fun i => D.compose (F i))
    refine ⟨J,fun x y he => ?_⟩
    have h0 : E.view x = E.view y := by simpa [J] using congrFun he 0
    have h1 : D.view x = D.view y := by
      apply hF
      funext i
      simpa [J] using congrFun he i.succ
    apply (cut h).injective
    exact Prod.ext h0 h1

end Lens

structure Lenses (m a n : ℕ) where
  coord : Fin m → Lens n a
  separate : Function.Injective fun x => fun i => (coord i).view x

def lenses (m a n : ℕ) (h : n=m*a) : Lenses m a n :=
  let he := Lens.exists_set m a n h
  ⟨he.choose,he.choose_spec⟩

end A57.Spin
end
