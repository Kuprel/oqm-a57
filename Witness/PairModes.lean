import Witness.Isolation
import Witness.Transform
import math.MixingClasses

/-!
# Orthonormal modes of a two-dimensional block

At a scalar block we keep the two coordinate axes. At a nonscalar block
with equal diagonal entries we use the equal and opposite vectors. These
choices make the support at a double root explicit.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open SpectralMixing Matrix Finset
namespace Double

abbrev Side := Fin 2

def twoBlock (s d b : ℤ) : Matrix Side Side ℝ :=
  !![((s:ℝ)-d)/2, (b:ℝ)/2; (b:ℝ)/2, ((s:ℝ)+d)/2]

theorem symmetric (s d b : ℤ) : (twoBlock s d b).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [twoBlock]

def axes (s : ℤ) : Modes (twoBlock s 0 0) where
  energy _ := s/2
  Q := 1
  cols := by simp
  rows := by simp
  decomp := by
    rw [one_mul,transpose_one,mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [twoBlock]

def equalQ : Matrix Side Side ℝ :=
  !![Transform.scale 1, Transform.scale 1; Transform.scale 1, -Transform.scale 1]

theorem equalCols : equalQᵀ * equalQ = 1 := by
  have h := Transform.scale_sq 1
  rw [pow_one] at h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,equalQ] <;> nlinarith

def opposed (s b : ℤ) : Modes (twoBlock s 0 b) where
  energy := ![((s:ℝ)+b)/2, ((s:ℝ)-b)/2]
  Q := equalQ
  cols := equalCols
  rows := mul_eq_one_comm.mp equalCols
  decomp := by
    have he : twoBlock s 0 b * equalQ =
        equalQ * diagonal ![((s:ℝ)+b)/2, ((s:ℝ)-b)/2] := by
      ext i j
      rw [Matrix.mul_diagonal,Matrix.mul_apply,Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [equalQ,twoBlock] <;> ring
    rw [← he,Matrix.mul_assoc,mul_eq_one_comm.mp equalCols,mul_one]

def pairModes (s d b : ℤ) : Modes (twoBlock s d b) :=
  if h : d = 0 then
    if k : b = 0 then by rw [h,k]; exact axes s
    else by rw [h]; exact opposed s b
  else modes (symmetric s d b)

theorem at_scalar (s : ℤ) : pairModes s 0 0 = axes s := by simp [pairModes]

theorem at_opposed {s b : ℤ} (h : b ≠ 0) : pairModes s 0 b = opposed s b := by
  simp [pairModes,h]

theorem pair_eq (s d b : ℤ) (i : Side) :
    (2*(pairModes s d b).energy i - s)^2 = (d:ℝ)^2 + (b:ℝ)^2 := by
  let P := pairModes s d b
  let t := P.energy i
  have hr : t ∈ (twoBlock s d b).charpoly.roots := by
    rw [P.roots_modes]
    exact Multiset.mem_map.mpr ⟨i,mem_univ i,rfl⟩
  have he := (Polynomial.mem_roots (twoBlock s d b).charpoly_monic.ne_zero).mp hr
  change (twoBlock s d b).charpoly.eval t = 0 at he
  rw [eval_charpoly,det_fin_two] at he
  simp [scalar_apply,twoBlock] at he
  change (2*t - s)^2 = _
  linear_combination 4 * he

namespace Design
variable {r c : ℕ} (B : Design r c)

def block (u : Site r c) := twoBlock (W B.total u) (W B.diff u) (W B.cross u)
def modesAt (u : Site r c) : Modes (B.block u) :=
  pairModes (W B.total u) (W B.diff u) (W B.cross u)

theorem eq_mode (u : Site r c) (i : Side) : B.equation u (2 * (B.modesAt u).energy i) := by
  unfold equation disc
  push_cast
  exact pair_eq _ _ _ _

theorem axesQ (u : Site r c) (hu : scalar u) : (B.modesAt u).Q = 1 := by
  unfold modesAt block
  rw [(B.scalar_eq u hu).1,(B.scalar_eq u hu).2,at_scalar]
  rfl

theorem axesEnergy (u : Site r c) (hu : scalar u) (i : Side) :
    (B.modesAt u).energy i = (W B.total u:ℝ)/2 := by
  unfold modesAt block
  rw [(B.scalar_eq u hu).1,(B.scalar_eq u hu).2,at_scalar]
  rfl

end Design
namespace Design
variable {r c : ℕ} (B : Design r c)

theorem origin_center : center (orig (Site r c)) := by
  simp [center,Site,Core,Region,Aux]

theorem active : ∃ x, B.diff x ≠ 0 := by
  by_contra! ha
  let i : Fin r := ⟨0,by have := B.length; omega⟩
  let u : Site r c := (((axis i,Word.zero r),Word.zero 2),Word.zero c)
  have hn : ¬center u := fun h => axis_ne i h
  have hz : W B.diff u = 0 := by simp [W,ha]
  apply B.nonsquare u hn
  rw [disc,hz,zero_pow (by decide : 2 ≠ 0),zero_add]
  exact ⟨_,sq _⟩

theorem cross_at_zero : W B.cross (orig _) ≠ 0 := by
  rw [(B.center_eq _ origin_center).2]
  obtain ⟨x,hx⟩ := B.active
  have h (y : Site r c) : phase (orig _) y = 1 := by
    rw [phase,orig,Equiv.apply_symm_apply,Word.at_zero]
  unfold cover W
  simp only [h,one_mul]
  exact ne_of_gt (sum_pos' (fun _ _ => abs_nonneg _) ⟨x,mem_univ _,abs_pos.mpr hx⟩)

theorem firstQ : (B.modesAt (orig _)).Q = equalQ := by
  unfold modesAt block
  rw [(B.center_eq _ origin_center).1,at_opposed B.cross_at_zero]
  rfl

theorem first_separated : Function.Injective (B.modesAt (orig _)).energy := by
  unfold modesAt block
  rw [(B.center_eq _ origin_center).1,at_opposed B.cross_at_zero]
  have hn : (W B.cross (orig _):ℝ) ≠ 0 := by exact_mod_cast B.cross_at_zero
  intro i j
  fin_cases i <;> fin_cases j <;> simp [opposed,-orig_prod] <;> intro h <;> apply hn <;> linarith

end Design

end Double
end A57.Witness
end
