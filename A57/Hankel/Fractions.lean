import A57.Hankel.Positive

/-!
# Testing two integral pairings on residues

If Bx, By and the entries of B are integral, the fractional parts of x
and y determine the pairing modulo one. We will apply this twice, to the
Gram matrix and to the Gram matrix with one additional step.
-/
set_option autoImplicit false
namespace A57.Hankel
open Matrix Finset
variable {V : Type*}

def Whole (t : ℚ) := (⌊t⌋ : ℚ) = t

instance (t : ℚ) : Decidable (Whole t) := by unfold Whole; infer_instance

theorem whole_iff (t : ℚ) : Whole t ↔ ∃ z : ℤ, t = z := by
  refine ⟨fun h => ⟨⌊t⌋,h.symm⟩,?_⟩
  rintro ⟨z,rfl⟩
  simp [Whole]

theorem Whole.add {a b : ℚ} (ha : Whole a) (hb : Whole b) : Whole (a+b) := by
  obtain ⟨i,rfl⟩ := (whole_iff a).mp ha
  obtain ⟨j,rfl⟩ := (whole_iff b).mp hb
  exact (whole_iff _).mpr ⟨i+j,by simp⟩

theorem Whole.sub {a b : ℚ} (ha : Whole a) (hb : Whole b) : Whole (a-b) := by
  obtain ⟨i,rfl⟩ := (whole_iff a).mp ha
  obtain ⟨j,rfl⟩ := (whole_iff b).mp hb
  exact (whole_iff _).mpr ⟨i-j,by simp⟩

theorem Whole.sub_iff {a b : ℚ} (hb : Whole b) : Whole (a-b) ↔ Whole a :=
  ⟨fun h => by simpa using h.add hb,fun h => h.sub hb⟩

def integral (x : Vec V) := ∀ i, Whole (x i)

def integralMatrix (A : Mat V) := ∀ i, integral (A i)

def floorVec (x : Vec V) : Vec V := fun i => (⌊x i⌋ : ℚ)
def residue (x : Vec V) : Vec V := x - floorVec x

theorem floor_integral (x : Vec V) : integral (floorVec x) :=
  fun _ => (whole_iff _).mpr ⟨_,rfl⟩

variable [Fintype V]

instance (x : Vec V) : Decidable (integral x) := by unfold integral; infer_instance
instance (A : Mat V) : Decidable (integralMatrix A) := by
  unfold integralMatrix
  let _ : DecidablePred (fun i => integral (A i)) := fun i => inferInstanceAs (Decidable (integral (A i)))
  exact Fintype.decidableForallFintype (p := fun i => integral (A i))

theorem integral.dot {x y : Vec V} (hx : integral x) (hy : integral y) : Whole (x ⬝ᵥ y) := by
  choose a ha using fun i => (whole_iff _).mp (hx i)
  choose b hb using fun i => (whole_iff _).mp (hy i)
  exact (whole_iff _).mpr ⟨∑ i, a i * b i,by simp [dotProduct,ha,hb]⟩

theorem integralMatrix.apply {B : Mat V} (h : integralMatrix B) {x : Vec V} (hx : integral x) :
    integral (B *ᵥ x) := fun i => (h i).dot hx

theorem integralMatrix.residue {B : Mat V} (h : integralMatrix B) {x : Vec V}
    (hx : integral (B *ᵥ x)) : integral (B *ᵥ residue x) := by
  rw [Hankel.residue,mulVec_sub]
  exact fun i => (hx i).sub (h.apply (floor_integral x) i)

theorem residue_test {B : Mat V} (h : integralMatrix B) (hs : Bᵀ = B) {x y : Vec V}
    (hx : integral (B *ᵥ x)) (hy : integral (B *ᵥ y)) :
    Whole (product B (residue x) (residue y)) ↔ Whole (product B x y) := by
  have step (u v : Vec V) (hv : integral (B *ᵥ v)) :
      Whole (product B (residue u) v) ↔ Whole (product B u v) := by
    rw [product,residue,sub_dotProduct]
    exact ((floor_integral u).dot hv).sub_iff
  rw [step _ _ (h.residue hy),symmetry hs,step _ _ hx,symmetry hs]

theorem orthogonal {B : Mat V} {j x y : Vec V} (hs : Bᵀ = B) (hp : Positive B)
    (hx : product B x x = 1) (hy : product B y y = 1)
    (hjx : product B j x = 1) (hjy : product B j y = 1)
    (hxy : Whole (product B x y)) (hn : x ≠ y) : product B x y = 0 := by
  have hn' : x + y ≠ 0 := by
    intro h0
    have e := congrArg (product B j) h0
    simp only [product,mulVec_add,dotProduct_add,mulVec_zero,dotProduct_zero] at e
    change product B j x + product B j y = 0 at e
    norm_num [hjx,hjy] at e
  have h₁ := hp _ (sub_ne_zero.mpr hn)
  have h₂ := hp _ hn'
  have h₃ := symmetry hs y x
  unfold product at *
  simp only [mulVec_sub,mulVec_add,sub_dotProduct,add_dotProduct,dotProduct_sub,dotProduct_add,
    hx,hy,h₃] at h₁ h₂
  obtain ⟨z,hz⟩ := (whole_iff _).mp hxy
  rw [hz] at h₁ h₂ ⊢
  have h0 : -1 < (z : ℚ) ∧ (z : ℚ) < 1 := by constructor <;> linarith
  have hz0 : -1 < z ∧ z < 1 := by exact_mod_cast h0
  rw [show z = 0 by omega,Int.cast_zero]

end A57.Hankel
