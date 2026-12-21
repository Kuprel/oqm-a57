import A57.Spin.Packing

/-!
# Specifying many sparse Walsh transforms at once
-/
set_option autoImplicit false
noncomputable section
namespace A57.Spin
open Finset Matrix
open scoped Classical

open A57.Witness A57.Witness.Double A57.Witness.Word
variable {l n m d g a b : ℕ}

/-- The auxiliary cube, before adjoining the one flag bit. -/
abbrev Space (g : ℕ) := Word (40*g)
abbrev Shape (g : ℕ) := Patch (40*g) (14*g)

structure Request (g : ℕ) where
  mag : Space g → ℤ
  atZero : ℤ
  feasible : ∃ D : Shape g, (∀ q, |fourier D.f q| = mag q) ∧
    fourier D.f (zero _) = atZero

namespace Request

theorem choose_sign (D : Shape g) (m : Space g → ℤ) (e : ℤ)
    (hf : ∀ q, |fourier D.f q| = m q) (hz : |e| = m (zero _)) :
    ∃ F : Shape g, (∀ q, |fourier F.f q| = m q) ∧ fourier F.f (zero _) = e := by
  rw [← hf] at hz
  rcases abs_eq_abs.mp hz with h|h
  · exact ⟨D,hf,h.symm⟩
  · refine ⟨D.signed (-1) (by decide),?_,?_⟩
    · intro q
      rw [Patch.transform_signed,neg_one_mul,abs_neg,hf]
    · rw [Patch.transform_signed,neg_one_mul,h]

def pure (a : ℕ) (ha : a ≤ 7*g) (s : Bool) : Request g where
  mag _ := 2^a
  atZero := pm s * 2^a
  feasible := by
    refine choose_sign ((Patch.full (n := 40*g) (a := a) (by omega)).pad (by omega)) _ _ ?_ ?_
    · intro q
      exact Patch.full_abs _ _
    · simp [abs_mul]

def test (E : Lens (40*g) g) (a : ℕ) (h1 : g ≤ a) (h2 : a ≤ 7*g) : Request g where
  mag q := if E.view q = zero g then 2^a else 0
  atZero := -(2:ℤ)^a
  feasible := by
    refine choose_sign ((Patch.gate E h1 (by omega)).pad (by omega)) _ _ ?_ ?_
    · intro q
      exact Patch.gate_abs E h1 (by omega) q
    · simp

def digit (E : Lens (40*g) 1) (a : ℕ) (h1 : 1 ≤ a) (h2 : a ≤ 7*g) : Request g where
  mag q := if E.view q = zero _ then 0 else 2^a
  atZero := 0
  feasible := by
    refine choose_sign ((Patch.contrast E h1 (by omega)).pad (by omega)) _ _ ?_ ?_
    · intro q
      exact Patch.contrast_abs E h1 (by omega) q
    · simp

def blank (g : ℕ) : Request g where
  mag _ := 0
  atZero := 0
  feasible := ⟨⟨fun _ => 0,by simp,by simp [supp]⟩,by simp,by simp⟩

end Request

structure Book {J : Type} (Q : J → Request g) where
  raw : J → Space g → ℤ
  valid : ∀ j x, |raw j x| = 0 ∨ |raw j x| = 1
  reserve : ∀ j, raw j (zero _) = 0
  exclusive : ∀ x i j, raw i x ≠ 0 → raw j x ≠ 0 → i = j
  mag : ∀ j q, |fourier (raw j) q| = (Q j).mag q
  atZero : ∀ j, fourier (raw j) (zero _) = (Q j).atZero

theorem capacity (hg : 1 ≤ g) (h : n ≤ 2^(4*g)) :
    (1+n * 2^(14*g))*2^(14*g) < (2:ℕ)^(40*g) := by
  have h1 : n * 2^(14*g) ≤ 2^(18*g) := by
    refine (Nat.mul_le_mul_right _ h).trans ?_
    rw [← pow_add,show 4*g+14*g = 18*g by omega]
  have h2 : 1+n * 2^(14*g) ≤ 2^(18*g+1) := by
    have : 0 < (2:ℕ)^(18*g) := by positivity
    rw [pow_succ]; omega
  refine (Nat.mul_le_mul_right _ h2).trans_lt ?_
  rw [← pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem fill {J : Type} [Fintype J] (Q : J → Request g) (hg : 1 ≤ g)
    (hj : Fintype.card J ≤ 2^(4*g)) : Nonempty (Book Q) := by
  choose D hd he using fun j => (Q j).feasible
  obtain ⟨w,hz,hx⟩ := Patch.arrange D univ (capacity hg (by rwa [card_univ]))
  refine ⟨⟨fun j => ((D j).move (w j)).f,fun j => ((D j).move (w j)).valid,
    fun j => hz j (mem_univ j),?_,?_,?_⟩⟩
  · intro x i j hi hj
    by_contra hn
    exact Finset.disjoint_left.mp (hx i (mem_univ _) j (mem_univ _) hn)
      (mem_supp.mpr hi) (mem_supp.mpr hj)
  · intro j q
    rw [Patch.transform_move,abs_mul,char_abs,one_mul,hd]
  · intro j
    rw [Patch.transform_move,at_zero,one_mul,he]

end A57.Spin
end
