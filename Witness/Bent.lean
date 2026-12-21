import Witness.Cuts
import Witness.SignedSums

/-!
# Flat signs, translated signs and restrictions to subspaces
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset
namespace Double
variable {X Y : Type} [Cube X] [Cube Y] [Fintype X] [Fintype Y]
variable {n m a j : ℕ}

structure Bend (X : Type) [Cube X] [Fintype X] (m : ℕ) where
  f : X → ℤ
  dual : X → ℤ
  unit : ∀ x, |f x| = 1
  sign : ∀ x, |dual x| = 1
  transform : ∀ u, W f u = 2^m * dual u

def standard (m : ℕ) : Bend (Word (2*m)) m where
  f := Tiles.bent m
  dual u := (Tiles.bent_sum m u).choose
  unit := Tiles.bent_abs m
  sign u := by
    rcases (Tiles.bent_sum m u).choose_spec.1 with h|h <;> simp [h]
  transform u := (Tiles.bent_sum m u).choose_spec.2

theorem W_transport (e : X ≃ Y) (h : ∀ u x, phase (e u) (e x) = phase u x)
    (f : Y → ℤ) (u : X) : W (fun x => f (e x)) u = W f (e u) := by
  rw [W,W,← Equiv.sum_comp e (fun y => phase (e u) y * f y)]
  simp only [h]

def flatSign (X : Type) [Cube X] [Fintype X] (h : dim X = 2*m) : Bend X m := by
  let e := (pack (X := X)).trans (Equiv.cast (congrArg Word h))
  have he (u x : X) : phase (e u) (e x) = phase u x := by
    have hc {p q : ℕ} (g : p = q) (v w : Word p) :
        char (Equiv.cast (congrArg Word g) v) (Equiv.cast (congrArg Word g) w) = char v w := by
      subst q
      rfl
    exact hc h (pack u) (pack x)
  exact ⟨fun x => (standard m).f (e x),fun x => (standard m).dual (e x),
    fun x => (standard m).unit (e x),fun x => (standard m).sign (e x),
    fun u => (W_transport e he (standard m).f u).trans ((standard m).transform _)⟩

theorem W_translate (f : Word n → ℤ) (v u : Word n) :
    W (fun x => f (Word.add v x)) u = char u v * W f u := by
  rw [W,← Equiv.sum_comp (Word.translate v)
    (fun x => phase u x * f (Word.add v x)),W,mul_sum]
  apply sum_congr rfl
  intro x _
  change char u (Word.add v x) * f (Word.add v (Word.add v x)) = _
  rw [multiplicative,cancel,phase_word,mul_assoc]

theorem W_cut (e : n = a+j) (f : Word j × Word a → ℤ) (u : Word n) :
    W (fun x => f (cut e x)) u = W f (cut e u) := by
  apply W_transport
  intro v x
  rw [phase_prod,phase_word,phase_word,phase_word,cut_char e v x]

theorem W_at (e : n = a+j) (p : Word j) (g : Word a → ℤ) (u : Word n) :
    W (fun x => pulse p (cut e x).1 * g (cut e x).2) u =
      char (cut e u).1 p * W g (cut e u).2 := by
  rw [W_cut e (fun y => pulse p y.1 * g y.2),W_prod,W_pulse,phase_word]

abbrev Aux := Word 2
abbrev auxSign : Bend Aux 1 := standard 1

@[simp] theorem aux_zero : auxSign.dual (zero 2) = 1 := by
  have h : W auxSign.f (zero 2) = 2 := by
    change fourier (Tiles.bent 1) (zero 2) = 2
    rw [fourier,halves]
    simp only [halves (n := 0),sum_zero]
    decide
  rw [auxSign.transform] at h
  omega

def delta (u : Aux) : ℤ := if u = zero 2 then 1 else 0

theorem delta_cases (u : Aux) : delta u = 0 ∨ delta u = 1 := by
  unfold delta
  split <;> simp

theorem W_aux (u : Aux) : W (fun _ => 1) u = 4 * delta u := by
  rw [W_one,orig_word,delta]
  change (if u = zero 2 then (2:ℤ)^2 else 0) = _
  split <;> rfl

@[simp] theorem aux_delta (u : Aux) : auxSign.dual u * delta u = delta u := by
  unfold delta
  split
  · subst u
    simp
  · simp

end Double
end A57.Witness
end
