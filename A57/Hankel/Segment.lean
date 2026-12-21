import A57.Hankel.Commutators

/-!
# A rational test for segment membership

The parameter is computed by a scalar quotient. In the proof we use
the affine equation with real coefficients, so there is no assumption
on the field of definition of any spectral projector.
-/
set_option autoImplicit false
namespace A57.Hankel
open Matrix Finset SpectralMixing.Layers.Exact
variable {V : Type*} [Fintype V]

def ratio (A B X : Mat V) := inner (B-A) (X-A) / inner (B-A) (B-A)

def Between (A B X : Mat V) : Prop :=
  let t := ratio A B X
  0 ≤ t ∧ t ≤ 1 ∧ X-A = t • (B-A)

instance [DecidableEq V] (A B X : Mat V) : Decidable (Between A B X) := by
  unfold Between
  infer_instance

noncomputable section

theorem ratio_eq {A B X : Mat V} (hne : A ≠ B) (t : ℝ)
    (he : liftMatrix X - liftMatrix A = t • (liftMatrix B - liftMatrix A)) :
    (ratio A B X : ℝ) = t := by
  have hn : liftMatrix B - liftMatrix A ≠ 0 := sub_ne_zero.mpr
    (fun h => hne (lift_injective h.symm))
  have hi (U : RealMat V) : inner U (t • U) = t * inner U U := by
    simp only [inner,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [ratio,Rat.cast_div,lift_inner,lift_inner,lift_sub,lift_sub,he,hi,mul_div_cancel_right₀ _
    (nonzero hn)]

theorem between_iff {A B X : Mat V} (hne : A ≠ B) :
    Between A B X ↔ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      liftMatrix X = (1-t) • liftMatrix A + t • liftMatrix B := by
  constructor
  · rintro ⟨hl,hr,he⟩
    refine ⟨ratio A B X,by exact_mod_cast hl,by exact_mod_cast hr,?_⟩
    have h := congrArg liftMatrix he
    rw [lift_sub,lift_smul,lift_sub,smul_sub] at h
    rw [sub_eq_iff_eq_add.mp h,sub_smul,one_smul]
    abel
  · rintro ⟨t,hl,hr,he⟩
    have h : liftMatrix X - liftMatrix A = t • (liftMatrix B - liftMatrix A) := by
      rw [he,smul_sub,sub_smul,one_smul]
      abel
    have ht := ratio_eq hne t h
    rw [← ht] at hl hr
    refine ⟨by exact_mod_cast hl,by exact_mod_cast hr,lift_injective ?_⟩
    rw [lift_sub,lift_smul,lift_sub,ht,h]

end
end A57.Hankel
