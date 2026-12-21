import A57.Spin.Lenses

/-!
# Ternary masks with a fixed bound on the support
-/
set_option autoImplicit false
noncomputable section
namespace A57.Spin
open Finset Matrix
open scoped Classical

open A57.Witness A57.Witness.Double A57.Witness.Word
variable {l n m d g a b : ℕ}

def supp (f : Word n → ℤ) := univ.filter fun x => f x ≠ 0

@[simp] theorem mem_supp {f : Word n → ℤ} {x : Word n} : x ∈ supp f ↔ f x ≠ 0 := by
  simp [supp]

structure Patch (n r : ℕ) where
  f : Word n → ℤ
  valid : ∀ x, |f x| = 0 ∨ |f x| = 1
  size : (supp f).card ≤ 2^r

namespace Patch
variable {r s : ℕ}

def pad (h : r ≤ s) (D : Patch n r) : Patch n s :=
  ⟨D.f,D.valid,D.size.trans (Nat.pow_le_pow_right (by decide) h)⟩

def pin (n : ℕ) : Patch n 0 where
  f := pulse (zero _)
  valid x := by unfold pulse; split <;> simp
  size := by
    have he : supp (pulse (zero n)) = {zero n} := by ext x; simp [pulse]
    simp [he]

def attach (E : Lens n a) (f : Word a → ℤ) (hf : ∀ x, |f x|=1)
    (D : Patch E.rest r) : Patch n (a+r) where
  f x := f (E.view x) * D.f (E.e x).2
  valid x := by rw [abs_mul,hf,one_mul]; exact D.valid _
  size := by
    have hs : supp (fun x => f (E.view x) * D.f (E.e x).2) ⊆
        (univ ×ˢ supp D.f).image E.e.symm := by
      intro x h
      have hd : D.f (E.e x).2 ≠ 0 := right_ne_zero_of_mul (mem_supp.mp h)
      exact mem_image.mpr ⟨E.e x,mem_product.mpr ⟨mem_univ _,mem_supp.mpr hd⟩,
        E.e.symm_apply_apply _⟩
    refine (card_le_card hs).trans (card_image_le.trans ?_)
    rw [card_product,card_univ,Word.card,pow_add]
    exact Nat.mul_le_mul_left _ D.size

theorem attached (E : Lens n a) (f : Word a → ℤ) (hf : ∀ x, |f x|=1)
    (D : Patch E.rest r) (q : Word n) :
    fourier (attach E f hf D).f q = fourier f (E.view q) * fourier D.f (E.e q).2 := by
  have he (x y : Word n) : phase (E.e x) (E.e y) = phase x y := by
    rw [phase_prod,phase_word,phase_word,phase_word,E.iso x y]
  exact (W_transport E.e he (fun y => f y.1 * D.f y.2) q).trans (W_prod f D.f _)

def full (h : 2*a ≤ n) : Patch n (2*a) :=
  pad (le_refl _) (attach (Lens.front h) (Tiles.bent a) (Tiles.bent_abs _) (pin _))

theorem full_abs (h : 2*a ≤ n) (q : Word n) :
    |fourier (full h).f q| = 2^a := by
  simp only [full,pad,attached,pin]
  rw [← W_word (pulse _),W_pulse,phase_word,char_end,mul_one]
  exact (sparse_bent a).2.1 _

def gate (E : Lens n b) (h1 : b ≤ a) (h2 : 2*a ≤ n) : Patch n (2*a) :=
  let hh : 2*(a-b) ≤ E.rest := by have := E.width; omega
  pad (by omega : b+2*(a-b) ≤ 2*a) (attach E (fun _ => 1) (by simp) (full hh))

theorem gate_abs (E : Lens n b) (h1 : b ≤ a) (h2 : 2*a ≤ n) (q : Word n) :
    |fourier (gate E h1 h2).f q| = if E.view q = zero b then 2^a else 0 := by
  simp only [gate,pad,attached]
  rw [← W_word (fun _ => 1),W_one,orig_word,abs_mul,full_abs]
  change |if E.view q = zero b then (2:ℤ)^b else 0| * 2^(a-b) = _
  split
  · rw [abs_of_pos (by positivity),← pow_add,Nat.add_sub_of_le h1]
  · simp

def contrast (E : Lens n 1) (h1 : 1 ≤ a) (h2 : 2*a ≤ n) : Patch n (2*a) :=
  let hh : 2*(a-1) ≤ E.rest := by have := E.width; omega
  pad (by omega : 1+2*(a-1) ≤ 2*a)
    (attach E (char (bit true nil)) (char_abs _) (full hh))

theorem contrast_abs (E : Lens n 1) (h1 : 1 ≤ a) (h2 : 2*a ≤ n) (q : Word n) :
    |fourier (contrast E h1 h2).f q| = if E.view q = zero _ then 0 else 2^a := by
  simp only [contrast,pad,attached]
  rw [fourier,orthogonal,abs_mul,full_abs]
  generalize E.view q = x
  cases x with
  | bit b y =>
    cases y
    cases b
    · simp [Word.zero]
    · simp [Word.zero]
      rw [← pow_succ',Nat.sub_add_cancel h1]

end Patch

end A57.Spin
end
