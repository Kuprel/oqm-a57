import A57.Hankel.Segment

/-!
# The arithmetic points retain all affine information

If the shift is realized by a symmetric matrix, the projected rational
matrices satisfy exactly the same affine equations as the rows of its
average mixing matrix. This includes every cross term at repeated roots.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Hankel
open Matrix Finset SpectralMixing SpectralMixing.Layers.Exact A57.Boundary
variable {V : Type*} [Fintype V] [LinearOrder V]
  {X F A : RealMat V} (R : Modes A) {T : Mat V} {x a b : V → ℚ} {u v w : V}

theorem outer_row (hx : X *ᵥ liftVec x = Pi.single u 1) :
    push (R.Qᵀ * X) (vecMulVec (liftVec x) (liftVec x)) =
      vecMulVec (R.Q.row u) (R.Q.row u) := by
  rw [push_outer,← mulVec_mulVec,hx,mulVec_single_one,col_transpose]

theorem affine (h : X * liftMatrix T = A * X) (hi : F * X = 1)
    (hx : X *ᵥ liftVec x = Pi.single u 1) (ha : X *ᵥ liftVec a = Pi.single v 1)
    (hb : X *ᵥ liftVec b = Pi.single w 1) (t : ℝ) :
    liftMatrix (point T x) = (1-t) • liftMatrix (point T a) + t • liftMatrix (point T b) ↔
      ∀ i, R.feature.row u i = (1-t)*R.feature.row v i + t*R.feature.row w i := by
  obtain ⟨P,hp,hk⟩ := point_map T
  rw [hp,hp,hp,← map_smul,← map_smul,← map_add,← sub_eq_zero,← map_sub,hk]
  change Vanishes (liftMatrix T) _ ↔ _
  rw [spectral_iff R h hi,map_sub,map_add,map_smul,map_smul,
    outer_row R hx,outer_row R ha,outer_row R hb]
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,sub_eq_zero,
    Matrix.row,vecMulVec,Modes.feature,of_apply]
  constructor
  · rintro he ⟨i,j⟩
    by_cases e : R.energy i = R.energy j
    · simpa only [e,↓reduceIte] using he i j e
    · simp [e]
  · intro he i j e
    simpa only [e,↓reduceIte] using he (i,j)

theorem row_affine (u v w : V) (t : ℝ) :
    (∀ i, R.feature.row u i = (1-t)*R.feature.row v i + t*R.feature.row w i) ↔
    ∀ y, R.mixing u y = (1-t)*R.mixing v y + t*R.mixing w y := by
  let r := R.feature.row
  let d := r u - ((1-t) • r v + t • r w)
  have hz (y : V) : d ⬝ᵥ r y = 0 ↔
      R.mixing u y = (1-t)*R.mixing v y + t*R.mixing w y := by
    simp only [d,r,feature_dot,sub_dotProduct,add_dotProduct,smul_dotProduct,
      smul_eq_mul,sub_eq_zero]
  rw [show (∀ i, R.feature.row u i = (1-t)*R.feature.row v i + t*R.feature.row w i) ↔
        d = 0 by simp [d,r,sub_eq_zero,funext_iff]]
  constructor
  · exact fun he y => (hz y).mp (by rw [he,zero_dotProduct])
  · intro he
    have hd (y : V) : d ⬝ᵥ r y = 0 := (hz y).mpr (he y)
    apply dotProduct_self_eq_zero.mp
    conv_lhs => rhs; change r u - ((1-t) • r v + t • r w)
    rw [dotProduct_sub,dotProduct_add,dotProduct_smul,dotProduct_smul,hd,hd,hd]
    simp

theorem same_point (h : X * liftMatrix T = A * X) (hi : F * X = 1)
    (ha : X *ᵥ liftVec a = Pi.single v 1) (hb : X *ᵥ liftVec b = Pi.single w 1) :
    point T a = point T b ↔ R.feature.row v = R.feature.row w := by
  simpa [funext_iff,lift_injective.eq_iff] using affine R h hi ha hb hb 0

theorem same_row (v w : V) :
    R.feature.row v = R.feature.row w ↔ R.mixing.row v = R.mixing.row w := by
  simpa [funext_iff,Matrix.row] using row_affine R v w w 0

theorem profile (h : X * liftMatrix T = A * X) (hi : F * X = 1)
    (hx : X *ᵥ liftVec x = Pi.single u 1) (ha : X *ᵥ liftVec a = Pi.single v 1)
    (hb : X *ᵥ liftVec b = Pi.single w 1) (hne : point T a ≠ point T b) :
    Between (point T a) (point T b) (point T x) ↔
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∀ i,
        R.feature.row u i = (1-t)*R.feature.row v i + t*R.feature.row w i := by
  simp only [between_iff hne,affine R h hi hx ha hb]

end A57.Hankel
end
