import Witness.ParityRows

/-!
# A common extra bit for all generators

A Walsh sign depending on the parity of a row makes each of the two
summands in a sparse row survive on exactly half of the columns. The
two halves partition all columns. This is the sign property required
by the Hadamard construction.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness.Jordan
open Matrix Finset
open scoped Kronecker
variable {V J : Type} [Fintype V] [DecidableEq V]
variable (A : System J V)

def twist : Mat (V × Bool) := .of fun x y => A.B x.1 y.1 * W x.2 (A.c x.1 ^^ y.2)

theorem twist_sign : Signs (twist A) := by
  intro x y
  simp [twist,abs_mul,A.sign _ _,signsW _ _]

theorem twist_ortho :
    twist A * (twist A)ᵀ = (Fintype.card (V × Bool) : ℝ) • (1 : Mat (V × Bool)) := by
  ext ⟨x,a⟩ ⟨y,b⟩
  have he : ∑ u, A.B x u * A.B y u = if x = y then (Fintype.card V : ℝ) else 0 := by
    simpa [mul_apply,one_apply] using congrArg (fun M => M x y) A.ortho
  rw [mul_apply,Fintype.sum_prod_type]
  simp only [transpose_apply,twist,of_apply,mul_mul_mul_comm (A.B _ _) _ (A.B _ _),
    ← mul_sum,← sum_mul,he,Matrix.smul_apply,one_apply,Fintype.card_prod,Fintype.card_bool,
    Prod.mk.injEq,smul_eq_mul]
  by_cases h : x = y
  · subst y
    cases a <;> cases b <;> cases e : A.c x <;> norm_num [Fintype.sum_bool,W]
  · simp [h]

def grow (D : Mat V) : Mat (V × Bool) := (1/2:ℝ) • (D ⊗ₖ W)

omit [Fintype V] [DecidableEq V] in
theorem grow_transpose (D : Mat V) : (grow D)ᵀ = grow Dᵀ := by
  rw [grow,transpose_smul,transpose_pair,symmW,grow]

theorem half_sum (a c b : Bool) :
    ∑ z, W a z * W z (c ^^ b) = if c = (a ^^ b) then 2 else 0 := by
  cases a <;> cases b <;> cases c <;> norm_num [W,Fintype.sum_bool]

theorem grow_sign (D : Mat V) (h : Sparse A.c D) : Signs (grow D * twist A) := by
  rintro ⟨x,a⟩ ⟨u,b⟩
  obtain ⟨y,hy,hD,h0⟩ := h x (a ^^ b)
  have block (z : V) :
      (∑ w, grow D (x,a) (z,w) * twist A (z,w) (u,b)) =
      if A.c z = (a ^^ b) then D x z * A.B z u else 0 := by
    trans ((1/2:ℝ)*D x z * A.B z u) * ∑ w, W a w * W w (A.c z ^^ b)
    · rw [mul_sum]
      refine sum_congr rfl fun w _ => ?_
      simp only [grow,Matrix.smul_apply,smul_eq_mul,kroneckerMap_apply,twist,of_apply]
      ring
    · rw [half_sum]
      split <;> ring
  rw [mul_apply,Fintype.sum_prod_type]
  simp only [block]
  rw [sum_eq_single y]
  · rw [if_pos hy,abs_mul,hD,A.sign,one_mul]
  · intro z _ hz
    split
    · rename_i he
      rw [h0 z he hz,zero_mul]
    · rfl
  · simp

theorem grow_product (D E : Mat V) :
    grow D * grow E = (1/2:ℝ) • ((D * E) ⊗ₖ (1 : Mat Bool)) := by
  rw [grow,grow,smul_mul_assoc,mul_smul_comm,← mul_kronecker_mul,squareW,kronecker_smul,
    smul_smul,smul_smul]
  norm_num

theorem grow_anti {D E : Mat V} (h : D*E + E*D = 0) :
    grow D * grow E + grow E * grow D = 0 := by
  rw [grow_product,grow_product,← smul_add,← add_kronecker,h,zero_kronecker,smul_zero]

/-- A family of matrices that can be paired with cyclic shifts. -/
structure Operators (J X : Type) [Fintype X] [DecidableEq X] where
  B : Mat X
  signs : Signs B
  ortho : B * Bᵀ = (Fintype.card X : ℝ) • (1 : Mat X)
  U : J → Mat X
  sign : ∀ i, Signs (U i * B)
  signT : ∀ i, Signs ((U i)ᵀ * B)
  nil : ∀ i, U i * U i = 0
  norm : ∀ i, U i * (U i)ᵀ + (U i)ᵀ * U i = (2:ℝ) • (1 : Mat X)
  pair : ∀ i j, i ≠ j → U i * U j + U j * U i = 0
  dual : ∀ i j, i ≠ j → U i * (U j)ᵀ + (U j)ᵀ * U i = 0

def operators : Operators J (V × Bool) where
  B := twist A
  signs := twist_sign A
  ortho := twist_ortho A
  U i := grow (A.D i)
  sign i := grow_sign A _ (A.sparse i)
  signT i := by rw [grow_transpose]; exact grow_sign A _ (A.sparseT i)
  nil i := by rw [grow_product,A.laws.nil,zero_kronecker,smul_zero]
  norm i := by
    rw [grow_transpose,grow_product,grow_product,← smul_add,← add_kronecker,A.laws.norm,
      smul_kronecker,one_kronecker_one,smul_smul]
    norm_num
  pair i j h := grow_anti (A.laws.pair i j h)
  dual i j h := by rw [grow_transpose]; exact grow_anti (A.laws.dual i j h)

theorem supply (J : Type) [Fintype J] :
    ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X), Nonempty (Operators J X) ∧
      Fintype.card X = 2^(Fintype.card J+1) := by
  obtain ⟨Z,_,_,⟨C⟩,h⟩ := System.exists_system J
  exact ⟨Z × Bool,inferInstance,inferInstance,⟨operators C⟩,by simp [h,pow_succ]⟩

end A57.Witness.Jordan
end
