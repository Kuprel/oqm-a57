import Witness.Sublinear

/-!
# Tensor products of normalized Hadamard matrices
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset JointLift
namespace Many
variable {r u g m n b t : ℕ}

variable {K : Type} [Fintype K] [DecidableEq K]

theorem finite_matrix {h : ℕ} (hh : Has h) : Nonempty (Hadamard (Fin h)) := by
  obtain ⟨I,_,_,⟨H⟩,hc⟩ := hh
  let e := Fintype.equivFinOfCardEq hc
  refine ⟨⟨.of (fun i j => H.C (e.symm i) (e.symm j)),e H.unit,?_,?_,H.q,
    H.positive,?_,?_⟩⟩
  · intro i
    simp [H.ones]
  · intro i j
    exact H.entry _ _
  · rw [Fintype.card_fin,← hc,H.size]
  · intro i j
    have hs := Equiv.sum_comp e.symm (fun k => H.C k (e.symm i) * H.C k (e.symm j))
    simpa only [Matrix.of_apply,H.inner,EmbeddingLike.apply_eq_iff_eq] using hs

structure Grid (K : Type) where
  h : K → ℕ
  M : ∀ i, Hadamard (Fin (h i))
  multiple : ∀ i, 256 ∣ h i

namespace Grid
variable (G : Grid K)

abbrev Label := ∀ i : K, Fin (G.h i)

def unit : G.Label := fun i => (G.M i).unit

def volume (s : Finset K) := ∏ i ∈ s, G.h i

omit [Fintype K] [DecidableEq K] in
theorem order (i : K) : G.h i = 2*(G.M i).q := by
  simpa using (G.M i).size

omit [Fintype K] [DecidableEq K] in
theorem pos (i : K) : 0 < G.h i := by
  rw [G.order i]
  have := (G.M i).positive
  omega

omit [Fintype K] [DecidableEq K] in
theorem volume_pos (s : Finset K) : 0 < G.volume s :=
  prod_pos fun i _ => G.pos i

omit [DecidableEq K] [Fintype K] in
theorem divides {s : Finset K} (hs : s.Nonempty) : 256 ∣ G.volume s := by
  obtain ⟨i,hi⟩ := hs
  exact dvd_trans (G.multiple i) (dvd_prod_of_mem G.h hi)

theorem cardinal : Fintype.card G.Label = G.volume univ := by
  simp [Label,Fintype.card_pi,volume]

omit [Fintype K] [DecidableEq K] in
theorem inner (i : K) (a b : Fin (G.h i)) :
    ∑ j, (G.M i).C j a * (G.M i).C j b = if a = b then (G.h i:ℝ) else 0 := by
  have he : (G.h i:ℝ) = 2*(G.M i).q := by exact_mod_cast G.order i
  rw [(G.M i).inner,he]

def basis (x y : G.Label) : ℝ := ∏ i, (G.M i).C (x i) (y i)

omit [DecidableEq K] in
theorem entry (x y : G.Label) : |G.basis x y| = 1 := by
  rw [basis,abs_prod]
  apply prod_eq_one
  intro i _
  exact (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mpr ((G.M i).entry _ _)

theorem ortho (x y : G.Label) :
    ∑ z, G.basis z x * G.basis z y = if x = y then (G.volume univ:ℝ) else 0 := by
  simp only [basis,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i z => (G.M i).C z (x i) * (G.M i).C z (y i))]
  simp only [G.inner,Fintype.prod_ite_zero,funext_iff,volume,Nat.cast_prod]

variable [Nonempty K]

def matrix : Hadamard G.Label where
  C := Matrix.of G.basis
  unit := G.unit
  ones x := by simp [basis,unit,Hadamard.ones]
  entry x y := (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (G.entry _ _)
  q := G.volume univ / 2
  positive := by
    have := G.divides univ_nonempty
    have := G.volume_pos univ
    omega
  size := by
    have := G.divides univ_nonempty
    rw [G.cardinal]
    omega
  inner x y := by
    have ht := G.divides univ_nonempty
    have he : (G.volume univ:ℝ) = 2*↑(G.volume univ / 2 : ℕ) := by
      exact_mod_cast (show G.volume univ = 2*(G.volume univ/2) by omega)
    simp only [Matrix.of_apply,G.ortho,he]

end Grid

end Many
end A57.Witness
end
