import A57.Quadratic
import Mathlib.NumberTheory.Fermat
import Mathlib.Data.Nat.GCD.BigOperators

/-!
# Disjoint square classes from successive Fermat numbers
-/
set_option autoImplicit false
noncomputable section
namespace A57.Spin
open Finset Matrix
open scoped Classical

/-- The tangent used on the axis with number i. -/
def step (i : ℕ) : ℕ := 2 ^ (2 ^ (i+1))
def rad (i : ℕ) : ℕ := Nat.fermatNumber (i+2)
def length (i : ℕ) : ℝ := Real.sqrt (rad i)

theorem step_pos (i : ℕ) : 0 < step i := by unfold step; positivity

theorem rad_eq (i : ℕ) : rad i = (step i)^2 + 1 := by
  rw [rad,Nat.fermatNumber,step,← pow_mul,pow_succ 2 (i+1)]

theorem length_pos (i : ℕ) : 0 < length i := by
  unfold length
  rw [rad_eq]
  positivity

theorem length_sq (i : ℕ) : length i ^ 2 = (rad i : ℝ) :=
  Real.sq_sqrt (by positivity)

theorem norm_step (i : ℕ) : length i ^ 2 = (step i : ℝ)^2 + 1 := by
  rw [length_sq,rad_eq]
  push_cast
  rfl

theorem not_square (i : ℕ) : ¬ IsSquare (rad i) := by
  rintro ⟨u,hu⟩
  rw [rad_eq,← sq] at hu
  rcases le_or_gt u (step i) with h|h
  · have he := Nat.pow_le_pow_left h 2
    omega
  · have he := Nat.pow_le_pow_left (Nat.succ_le_of_lt h) 2
    nlinarith [step_pos i]

variable {I : Type} (k : I ↪ ℕ)

theorem product_not_square (s : Finset I) (hs : s.Nonempty) :
    ¬IsSquare ((∏ i ∈ s, rad (k i) : ℕ) : ℚ) := by
  rw [Rat.isSquare_natCast_iff]
  rintro ⟨m,hm⟩
  obtain ⟨i,hi⟩ := hs
  have hc : (rad (k i)).Coprime (∏ j ∈ s.erase i, rad (k j)) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro j hj
    apply Nat.coprime_fermatNumber_fermatNumber
    exact fun e => (mem_erase.mp hj).1 (k.injective (Nat.add_right_cancel e).symm)
  have hunit : IsUnit (GCDMonoid.gcd (rad (k i)) (∏ j ∈ s.erase i, rad (k j))) := by
    change IsUnit (Nat.gcd _ _)
    rw [hc.gcd_eq_one]
    exact isUnit_one
  rw [← mul_prod_erase s _ hi,← sq] at hm
  obtain ⟨d,hd⟩ := exists_eq_pow_of_mul_eq_pow hunit hm
  exact not_square (k i) ⟨d,hd.trans (sq d)⟩

open Polynomial
variable [Fintype I]

def polynomial : ℚ[X] := ∏ i, (X^2 - C (rad (k i) : ℚ))

theorem polynomial_ne : polynomial k ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => X_pow_sub_C_ne_zero (by decide) _

theorem splits : ((polynomial k).map (algebraMap ℚ ℝ)).Splits := by
  unfold polynomial
  rw [Polynomial.map_prod]
  refine Splits.prod fun i _ => ?_
  rw [Polynomial.map_sub,Polynomial.map_pow,map_X,map_C,map_natCast,
    ← length_sq,map_pow,sq_sub_sq]
  exact (Splits.X_add_C _).mul (Splits.X_sub_C _)

abbrev Extension := IntermediateField.adjoin ℚ ((polynomial k).rootSet ℝ)

instance split_field : IsSplittingField ℚ (Extension k) (polynomial k) :=
  IntermediateField.adjoin_rootSet_isSplittingField (splits k)

instance extension_finite : FiniteDimensional ℚ (Extension k) :=
  IsSplittingField.finiteDimensional _ (polynomial k)

instance extension_normal : IsGalois ℚ (Extension k) :=
  isGalois_iff.mpr ⟨inferInstance,Normal.of_isSplittingField (polynomial k)⟩

def root (i : I) : Extension k := by
  refine ⟨length (k i),IntermediateField.subset_adjoin _ _ ?_⟩
  rw [mem_rootSet_of_ne (polynomial_ne k),polynomial,map_prod]
  refine prod_eq_zero (mem_univ i) ?_
  rw [map_sub,map_pow,aeval_X,aeval_C,map_natCast,length_sq,sub_self]

theorem root_sq (i : I) : root k i ^ 2 = (rad (k i) : Extension k) := by
  apply (algebraMap (Extension k) ℝ).injective
  rw [map_pow,map_natCast]
  exact length_sq _

theorem root_ne (i : I) : root k i ≠ 0 := by
  intro e
  have h := congrArg (algebraMap (Extension k) ℝ) e
  rw [map_zero] at h
  exact (length_pos (k i)).ne' h

end A57.Spin
end
