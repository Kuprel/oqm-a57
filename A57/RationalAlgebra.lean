import A57.Packets

/-!
# The rational algebra in split coordinates

Every selected system yields a commutative rational algebra of dimension
equal to the order. Its embeddings in the complex numbers are exactly
the displayed real coordinate evaluations. Its coordinates are closed
under pointwise inversion with the convention that the inverse of zero
is zero.
-/

set_option autoImplicit false
noncomputable section
namespace A57.Order.RootCode
open Matrix Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] (C : RootCode V)

theorem defined_zero : C.Defined 0 := by
  intro i j
  rw [C.read_eq,map_zero,Matrix.zero_apply]
  exact rat_zero

theorem defined_const (q : ℚ) : C.Defined (algebraMap ℚ (V → ℝ) q) := by
  have e : algebraMap ℚ (V → ℝ) q = (q:ℝ) • (1:V → ℝ) := by
    ext i
    simp
  intro i j
  rw [e,C.read_eq,map_smul,Matrix.smul_apply,smul_eq_mul,← C.read_eq]
  exact rat.mul ⟨q,rfl⟩ (C.defined_one i j)

def K : Subalgebra ℚ (V → ℝ) where
  carrier := {x | C.Defined x}
  one_mem' := C.defined_one
  zero_mem' := C.defined_zero
  add_mem' := fun hx hy => Defined.add hx hy
  mul_mem' := fun hx hy => Defined.mul hx hy
  algebraMap_mem' := C.defined_const

variable {C} {z x : V → ℝ} (h : C.Keep z)

include h in
theorem mem_K : x ∈ C.K ↔ C.RationalSpan x :=
  ⟨rational_expansion h,span_defined h⟩

include h in
theorem pseudoinverse (hx : x ∈ C.K) : x⁻¹ ∈ C.K := by
  obtain ⟨F⟩ := C.choose_retraction z h
  obtain ⟨y,hy⟩ := project_exists h F x⁻¹
  have hp := hy.mul (C.K.mul_mem hx hx)
  have he : x⁻¹*(x*x) = x := by
    funext i
    simp only [Pi.mul_apply,Pi.inv_apply]
    by_cases hn : x i = 0
    · simp [hn]
    · rw [← mul_assoc,inv_mul_cancel₀ hn,one_mul]
  rw [he] at hp
  have eq : y*(x*x) = x := hp.eq hx
  have hyx : x⁻¹ = y*y*x := by
    funext i
    have e : y i*(x i*x i) = x i := congrFun eq i
    simp only [Pi.inv_apply,Pi.mul_apply]
    by_cases hn : x i = 0
    · simp [hn]
    · have e' : y i*x i = 1 := mul_right_cancel₀ hn (by rw [mul_assoc,e,one_mul])
      rw [mul_assoc,e',mul_one]
      exact (eq_inv_of_mul_eq_one_left e').symm
  rw [hyx]
  exact C.K.mul_mem (C.K.mul_mem hy.defined hy.defined) hx

def qpoint (u : V) : C.K := ⟨C.point u,point_defined h u⟩

def synth : (V → ℚ) →ₗ[ℚ] C.K where
  toFun a := ∑ u, a u • qpoint h u
  map_add' a b := by simp [add_smul,sum_add_distrib]
  map_smul' r a := by simp [Finset.smul_sum,mul_smul]

theorem synth_apply (a : V → ℚ) (i : V) :
    (synth h a).val i = ∑ u, (a u:ℝ)*C.point u i := by
  change (C.K.val (∑ u, a u • qpoint h u)) i = _
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,Rat.smul_def]
  rfl

theorem synth_bijective : Function.Bijective (synth h) := by
  constructor
  · intro a b he
    funext u
    have ha := C.unique_expansion (synth_apply h a) u
    have hb := C.unique_expansion (synth_apply h b) u
    rw [he,hb] at ha
    exact_mod_cast ha.symm
  · rintro ⟨x,hx⟩
    obtain ⟨a,ha⟩ := (mem_K h).mp hx
    exact ⟨a,Subtype.ext (funext fun i => (synth_apply h a i).trans (ha i).symm)⟩

def rationalEquiv : (V → ℚ) ≃ₗ[ℚ] C.K :=
  LinearEquiv.ofBijective (synth h) (synth_bijective h)

include h in
theorem finite_K : Module.Finite ℚ C.K :=
  Module.Finite.of_surjective (synth h) (synth_bijective h).2

include h in
theorem degree_K : Module.finrank ℚ C.K = Fintype.card V :=
  (rationalEquiv h).symm.finrank_eq.trans (Module.finrank_pi ℚ)

variable (C)

def eval (i : V) : C.K →ₐ[ℚ] ℝ :=
  (Pi.evalAlgHom ℚ (fun _ : V => ℝ) i).comp C.K.val

def place (i : V) : C.K →ₐ[ℚ] ℂ :=
  (IsScalarTower.toAlgHom ℚ ℝ ℂ).comp (C.eval i)

theorem place_apply (i : V) (x : C.K) : C.place i x = (x.val i:ℂ) := rfl

variable {C}
include h in
theorem place_injective : Function.Injective C.place := by
  intro i j he
  have eq (u : V) : C.point u i = C.point u j := by
    apply Complex.ofReal_injective
    exact DFunLike.congr_fun he (qpoint h u)
  by_contra hn
  have hij := congrArg (fun m : Matrix V V ℝ => m i j) C.orthogonal
  have hii := congrArg (fun m : Matrix V V ℝ => m i i) C.orthogonal
  simp only [Matrix.mul_apply,transpose_apply,Matrix.one_apply,if_pos,if_neg hn,frame,
    of_apply,← eq] at hii hij
  have ez : (∑ u, C.p i*C.point u i * (C.p i*C.point u i))*C.p j =
      (∑ u, C.p i*C.point u i * (C.p j*C.point u i))*C.p i := by
    rw [Finset.sum_mul,Finset.sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  rw [hii,hij,one_mul,zero_mul] at ez
  exact C.nz j ez

include h in
theorem all_places : Function.Bijective C.place := by
  let _ := finite_K h
  have hi := place_injective h
  apply (Nat.bijective_iff_injective_and_card C.place).mpr
  refine ⟨hi,le_antisymm (Nat.card_le_card_of_injective _ hi) ?_⟩
  exact (card_algHom_le_finrank ℚ C.K ℂ).trans_eq
    ((degree_K h).trans Nat.card_eq_fintype_card.symm)

end A57.Order.RootCode
end
