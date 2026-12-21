import A57.Boundary.Rigidity

/-!
# Intrinsic marking

Two vertices mark the ends of the segment of average mixing rows.
The marking is defined without choosing eigenvectors or eigenvalues.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Boundary
open Matrix SpectralMixing
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

def Endpoints (B : Matrix V V ℝ) (p : Bool → V) : Prop :=
  B.row (p false) ≠ B.row (p true) ∧
  ∀ u, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∀ v,
    B u v = (1-t)*B (p false) v + t*B (p true) v

variable {A : Matrix V V ℝ} (R : Modes A)

theorem feature_dot (u v : V) :
    R.mixing u v = R.feature.row u ⬝ᵥ R.feature.row v := by
  rw [R.gram,Matrix.mul_apply]
  rfl

theorem feature_line (hs : R.Split) (a b u : V) (t : ℝ) :
    (∀ v, R.mixing u v = (1-t)*R.mixing a v + t*R.mixing b v) ↔
    ∀ i, (R.Q u i)^2 = (1-t)*(R.Q a i)^2 + t*(R.Q b i)^2 := by
  let r := R.feature.row
  let x := r u - ((1-t) • r a + t • r b)
  have h : (∀ v, R.mixing u v = (1-t)*R.mixing a v + t*R.mixing b v) ↔ x = 0 := by
    simp only [feature_dot]
    constructor
    · intro g
      have he (v : V) : x ⬝ᵥ r v = 0 := by
        unfold x
        rw [sub_dotProduct,add_dotProduct,smul_dotProduct,smul_dotProduct]
        simpa [r,smul_eq_mul] using sub_eq_zero.mpr (g v)
      apply dotProduct_self_eq_zero.mp
      conv_lhs => rhs; change r u - ((1-t) • r a + t • r b)
      rw [dotProduct_sub,dotProduct_add,dotProduct_smul,dotProduct_smul,he,he,he]
      simp
    · intro g v
      have e : r u = (1-t) • r a + t • r b := sub_eq_zero.mp g
      change r u ⬝ᵥ r v = _
      rw [e,add_dotProduct,smul_dotProduct,smul_dotProduct]
      rfl
  rw [h]
  constructor
  · intro hx i
    have e : r u = (1-t) • r a + t • r b := sub_eq_zero.mp hx
    simpa only [r,Matrix.row,Pi.add_apply,Pi.smul_apply,smul_eq_mul,R.diag_entry] using
      congrFun e (i,i)
  · intro he
    apply sub_eq_zero.mpr
    funext ⟨i,j⟩
    simp only [r,Matrix.row,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    by_cases hij : i = j
    · rw [hij,R.diag_entry,R.diag_entry,R.diag_entry,he]
    · rw [hs.off _ _ _ hij,hs.off _ _ _ hij,hs.off _ _ _ hij]
      ring

theorem endpoints_iff (hs : R.Split) (p : Bool → V) :
    Endpoints R.mixing p ↔
      (∃ i, (R.Q (p false) i)^2 ≠ (R.Q (p true) i)^2) ∧
      ∀ u, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∀ i,
        (R.Q u i)^2 = (1-t)*(R.Q (p false) i)^2 + t*(R.Q (p true) i)^2 := by
  have he : R.mixing.row (p false) = R.mixing.row (p true) ↔
      ∀ i, (R.Q (p false) i)^2 = (R.Q (p true) i)^2 := by
    simpa [funext_iff,Matrix.row] using
      feature_line R hs (p true) (p true) (p false) 0
  simp only [Endpoints,ne_eq,he,not_forall,feature_line R hs]

theorem Extension.marked {D : Data V} (E : Extension D) (e : V ≃ ↥E.shell)
    [DecidableRel (E.graph e).Adj] : Endpoints (timeAverage (E.graph e)) (E.label e) := by
  rw [timeAverage_eq,averageMixing,Modes.mixing_independent _ (E.modes e),
    endpoints_iff _ (E.split e)]
  simp only [modes,frame,of_apply,E.at_label,Data.mark]
  exact ⟨D.varies,fun u => by
    obtain ⟨t,hl,hr,_,h⟩ := (e u).property.2.2.2
    exact ⟨t,hl,hr,h⟩⟩

end A57.Boundary
end
