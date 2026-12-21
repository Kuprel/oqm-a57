import Witness.Resolution
import Witness.Transform

/-!
# Symmetric binary edge matrices from Hadamard columns

At any chosen displacement one nonconstant column supplies a sign matrix.
In the column basis the new matrix acts only on the constant direction and
on that column. The two eigenvalues are half the order, with the indicated
sign on the selected column.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Matrix Finset

structure Hadamard (I : Type) [Fintype I] [DecidableEq I] where
  C : Matrix I I ℝ
  unit : I
  ones : ∀ i, C i unit = 1
  entry : ∀ i j, C i j = 1 ∨ C i j = -1
  q : ℕ
  positive : 0 < q
  size : Fintype.card I = 2*q
  inner : ∀ i j, (∑ k, C k i * C k j) = if i = j then 2*(q:ℝ) else 0

namespace Hadamard
variable {I : Type} [Fintype I] [DecidableEq I] (H : Hadamard I)

def scale : ℝ := (Real.sqrt (2*(H.q:ℝ)))⁻¹

theorem scale_sq : H.scale ^ 2 * (2*(H.q:ℝ)) = 1 := by
  have hp := H.positive
  rw [scale,inv_pow,Real.sq_sqrt (by positivity),inv_mul_cancel₀ (by positivity)]

theorem scale_ne : H.scale ≠ 0 := by
  intro e
  have h := H.scale_sq
  simp [e] at h

def standard : Flat I where
  U := .of fun i j => H.scale * H.C i j
  ortho := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [transpose_apply,of_apply,mul_mul_mul_comm H.scale _ H.scale,← mul_sum,H.inner]
    by_cases h : i = j
    · simpa [h,one_apply,sq] using H.scale_sq
    · simp [h,one_apply]
  weight := H.scale^2
  nonzero := pow_ne_zero 2 H.scale_ne
  constant i j := by
    rcases H.entry i j with h|h <;> simp [h]

def edge (k : I) (a : ℤ) : Matrix I I ℝ :=
  .of fun i j => (1 + (a:ℝ) * H.C i k * H.C j k)/2

theorem symmetric (i j k : I) (a : ℤ) : H.edge k a i j = H.edge k a j i := by
  simp only [edge,of_apply]
  ring

theorem binary (i j k : I) (a : ℤ) (ha : a = 1 ∨ a = -1) :
    H.edge k a i j = 0 ∨ H.edge k a i j = 1 := by
  rcases H.entry i k with hx|hx <;> rcases H.entry j k with hy|hy <;>
    rcases ha with rfl|rfl <;> norm_num [edge,hx,hy]

theorem action (i j k : I) (a : ℤ) (hk : k ≠ H.unit) :
    (∑ l, H.edge k a i l * H.standard.U l j) = H.standard.U i j * H.q *
      ((if j = H.unit then 1 else if k = j then a else 0 : ℤ) : ℝ) := by
  have total : ∑ l, H.C l j = if H.unit = j then 2*(H.q:ℝ) else 0 := by
    simpa only [H.ones,one_mul] using H.inner H.unit j
  have split (l : I) : H.edge k a i l * H.standard.U l j =
      H.scale/2 * H.C l j + (H.scale * a * H.C i k / 2) * (H.C l k * H.C l j) := by
    simp only [edge,standard,of_apply]
    ring
  simp only [split,sum_add_distrib,← mul_sum,total,H.inner]
  by_cases hj : j = H.unit
  · subst j
    simp [hk,H.ones,standard]
    ring
  · by_cases he : k = j
    · subst k
      simp [hj,Ne.symm hj,standard]
      ring
    · simp [hj,Ne.symm hj,he]

end Hadamard

namespace Flat
variable {I : Type} [Fintype I] [DecidableEq I] (F : Flat I)

def walsh (n : ℕ) : Flat (Word n × I) where
  U := .of fun x u => Transform.scale n * (Word.char u.1 x.1 : ℝ) * F.U x.2 u.2
  ortho := by
    ext ⟨u,i⟩ ⟨v,j⟩
    rw [Matrix.mul_apply,Fintype.sum_prod_type]
    have aux (x : Word n) :
        (∑ k, (Transform.scale n * (Word.char u x : ℝ) * F.U k i) *
          (Transform.scale n * Word.char v x * F.U k j)) =
        ((Word.char u x : ℝ) * Word.char v x) *
          (Transform.scale n ^ 2 * (F.Uᵀ * F.U) i j) := by
      rw [Matrix.mul_apply,mul_sum,mul_sum]
      exact sum_congr rfl fun k _ => by simp only [transpose_apply]; ring
    simp only [transpose_apply,of_apply,aux,← sum_mul,Transform.inner,F.ortho]
    by_cases h : u = v
    · subst v
      rw [if_pos rfl,← mul_assoc,mul_comm ((2:ℝ)^n),Transform.scale_sq,one_mul]
      simp [one_apply]
    · simp [h,one_apply]
  weight := Transform.scale n ^ 2 * F.weight
  nonzero := mul_ne_zero (pow_ne_zero 2 (Transform.scale_ne _)) F.nonzero
  constant x u := by
    have hh : (Word.char u.1 x.1 : ℝ)^2 = 1 := by
      rw [sq]
      exact_mod_cast Word.square u.1 x.1
    simp only [of_apply,mul_pow,hh,mul_one,F.constant]

end Flat
end A57.Witness
end
