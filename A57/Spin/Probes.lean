import A57.Spin.Book
import A57.Spin.Digits

/-!
# Detecting every Walsh frequency with forty short lists
-/
set_option autoImplicit false
noncomputable section
namespace A57.Spin
open Finset Matrix
open scoped Classical

open A57.Witness A57.Witness.Double A57.Witness.Word
variable {l n m d g a b : ℕ}

structure Output {J : Type} (Q : J → Request g) where
  v : J → Space g → ℤ
  mag : ∀ j q, |v j q| = (Q j).mag q
  origin : ∀ j, v j (zero _) = (Q j).atZero

def Book.output {J : Type} {Q : J → Request g} (B : Book Q) : Output Q :=
  ⟨fun j => fourier (B.raw j),B.mag,B.atZero⟩

def Output.pull {J K : Type} {Q : J → Request g} (D : Output Q) (f : K → J) :
    Output (fun k => Q (f k)) := ⟨fun k => D.v (f k),fun k => D.mag (f k),fun k => D.origin (f k)⟩

abbrev Chunk := Fin 40
abbrev Probe (g : ℕ) := Chunk × (Bool ⊕ Fin g)

def pieces (g : ℕ) := lenses 40 g (40*g) rfl
def units (g : ℕ) := lenses g 1 g (by omega)

def atBit (i : Chunk) (j : Fin g) := ((pieces g).coord i).compose ((units g).coord j)

theorem one_eq (x y : Word 1) (he : x = zero 1 ↔ y = zero 1) : x=y := by
  cases x with
  | bit a x =>
    cases y with
    | bit b y => cases x; cases y; cases a <;> cases b <;> simp [Word.zero] at he ⊢

theorem pieces_eq {q r : Space g}
    (he : ∀ i j, (atBit (g := g) i j).view q = zero _ ↔ (atBit i j).view r = zero _) :
    q=r := by
  apply (pieces g).separate
  funext i
  apply (units g).separate
  funext j
  exact one_eq _ _ (he i j)

def probe (hg : 100 ≤ g) : Probe g → Request g
  | (i,.inl false) => Request.pure (g+2*i.val) (by omega) false
  | (i,.inl true) => Request.test ((pieces g).coord i) (g+2*i.val) (by omega) (by omega)
  | (i,.inr j) => Request.digit (atBit i j) (5*g+2*j.val) (by omega) (by omega)

namespace Probe
variable {hg : 100 ≤ g} (D : Output (probe hg))

def test (q : Space g) (i : Chunk) :=
  D.v (i,.inl false) q + D.v (i,.inl true) q

def detector (q : Space g) := ∑ i, test D q i

def record (q : Space g) (i : Chunk) := ∑ j, D.v (i,.inr j) q

theorem low_zero : detector D (zero _) = 0 := by
  unfold detector
  apply sum_eq_zero
  intro i _
  rw [test,D.origin,D.origin]
  simp [probe,Request.pure,Request.test,pm]

theorem main (q : Space g) (i : Chunk) : |D.v (i,.inl false) q| = 2^(g+2*i.val) :=
  D.mag (i,.inl false) q

theorem gate (q : Space g) (i : Chunk) :
    |D.v (i,.inl true) q| =
      if ((pieces g).coord i).view q = zero _ then 2^(g+2*i.val) else 0 :=
  D.mag (i,.inl true) q

theorem band (q : Space g) (i : Chunk) (h : test D q i ≠ 0) :
    ord (g+2*i.val) (test D q i) ∨ ord (g+2*i.val+1) (test D q i) := by
  have ht : -D.v (i,.inl true) q = 0 ∨ |-D.v (i,.inl true) q| = 2^(g+2*i.val) := by
    rw [neg_eq_zero,abs_neg,← abs_eq_zero (a := D.v (i,.inl true) q),gate]
    split <;> simp
  simpa only [sub_neg_eq_add,test] using digit_gap (Or.inr (main D q i)) ht
    (by simpa [test] using h)

theorem detects {q : Space g} (hq : q ≠ zero _) :
    ∃ k < g+2*40, ord k (detector D q) := by
  apply gap_sum (e := Fin.val) Fin.val_injective (fun i => i.isLt) (band D q)
  by_contra! he
  apply hq
  apply (pieces g).separate
  funext i
  simp only [Lens.view_zero]
  by_contra hn
  have hv : D.v (i,.inl true) q = 0 := abs_eq_zero.mp ((gate D q i).trans (if_neg hn))
  have hh := he i
  rw [test,hv,add_zero] at hh
  exact (ord.pure (main D q i)).ne hh

theorem low_div (q : Space g) : (2:ℤ)^g ∣ detector D q := by
  apply dvd_sum
  intro i _
  by_cases he : test D q i = 0
  · rw [he]; exact dvd_zero _
  rcases band D q i he with h|h
  · exact dvd_trans (pow_dvd_pow _ (Nat.le_add_right _ _)) h.dvd
  · exact dvd_trans (pow_dvd_pow _ (by omega : g ≤ g + 2*i.val + 1)) h.dvd

end Probe

end A57.Spin
end
