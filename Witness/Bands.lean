import Witness.Change

/-!
# Binary edge families in a common Hadamard basis
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset
namespace JointLift
variable {n b l t : ℕ}

open Matrix
variable {I : Type} [Fintype I] [DecidableEq I] {H : Hadamard I}

structure Band (H : Hadamard I) (n : ℕ) where
  raw : Word n → Matrix I I ℝ
  binary : ∀ x i j, raw x i j = 0 ∨ raw x i j = 1
  symmetric : ∀ x i j, raw x i j = raw x j i
  coeff : I → Word n → ℤ
  action : ∀ x i j, (∑ k, raw x i k * H.standard.U k j) =
    H.standard.U i j * (coeff j x : ℝ)

namespace Band
variable (B : Band H n)

def empty (H : Hadamard I) (n : ℕ) : Band H n where
  raw _ := 0
  binary _ _ _ := Or.inl rfl
  symmetric _ _ _ := rfl
  coeff _ _ := 0
  action _ _ _ := by simp

def move (e : Word t ≃ Word n) : Band H t where
  raw x := B.raw (e x)
  binary _ := B.binary _
  symmetric _ := B.symmetric _
  coeff i x := B.coeff i (e x)
  action _ := B.action _

def value (u : Word n) (j : I) := fourier (B.coeff j) u

theorem moved (e : Word t ≃ Word n) (he : ∀ u x, char (e u) (e x) = char u x)
    (u : Word t) (j : I) : (B.move e).value u j = B.value (e u) j := by
  unfold value
  rw [fourier,fourier,← Equiv.sum_comp e (fun x => char (e u) x * B.coeff j x)]
  simp only [move,he]

theorem eigen (x u : Word n × I) :
    (∑ y : Word n × I, B.raw (Word.add x.1 y.1) x.2 y.2 * (H.standard.walsh n).U y u) =
      (H.standard.walsh n).U x u * B.value u.1 u.2 := by
  rcases x with ⟨x,i⟩
  rcases u with ⟨u,j⟩
  rw [Fintype.sum_prod_type]
  have he (y : Word n) :
      (∑ k, B.raw (Word.add x y) i k * (H.standard.walsh n).U (y,k) (u,j)) =
      (Transform.scale n * H.standard.U i j) *
        ((B.coeff j (Word.add x y):ℝ) * char u y) := by
    trans (Transform.scale n * (char u y : ℝ)) *
      ∑ k, B.raw (Word.add x y) i k * H.standard.U k j
    · rw [mul_sum]
      exact sum_congr rfl fun k _ => by simp only [Flat.walsh,of_apply]; ring
    · rw [B.action]; ring
  simp only [he,← mul_sum,Displacements.sum_char]
  simp only [Flat.walsh,of_apply,value]
  ring

end Band

/-- The action of a binary sign matrix with its diagonal complemented.
The raw expression uses a sign edge and a diagonal correction. -/
def complement (H : Hadamard I) (k : I) (s : ℤ) : Matrix I I ℝ :=
  .of fun i j => H.edge k (-s) i j + if i = j then (s:ℝ) else 0

theorem bits (H : Hadamard I) (k i j : I) {s : ℤ} (hs : |s| = 1) :
    complement H k s i j = 0 ∨ complement H k s i j = 1 := by
  rw [abs_eq (by decide : (0:ℤ) ≤ 1)] at hs
  by_cases h : i = j
  · subst j
    rcases H.entry i k with he|he <;> rcases hs with rfl|rfl <;>
      norm_num [complement,Hadamard.edge,he]
  · simp only [complement,of_apply,if_neg h,add_zero]
    apply H.binary
    omega

theorem response {k : I} (hk : k ≠ H.unit) (i j : I) (s : ℤ) :
    (∑ r, complement H k s i r * H.standard.U r j) =
      H.standard.U i j * ((if j = H.unit then (H.q:ℤ) else 0) + s -
        (H.q:ℤ)*(if k = j then s else 0) : ℤ) := by
  simp only [complement,of_apply,add_mul,sum_add_distrib,H.action _ _ _ _ hk,
    ite_mul,zero_mul,sum_ite_eq,mem_univ,↓reduceIte]
  by_cases h : j = H.unit
  · subst j
    simp [hk]
    ring
  · by_cases e : k = j <;> simp [h,e] <;> ring

end JointLift
end A57.Witness
end
