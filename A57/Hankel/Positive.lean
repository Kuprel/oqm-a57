import A57.Hankel.Projection

/-!
# Exact positive definiteness by completing the square

The elimination test uses only rational arithmetic. Its meaning is
strict positivity on nonzero rational vectors, enough for the shell.
-/
set_option autoImplicit false
namespace A57.Hankel
open Matrix Finset SpectralMixing.Layers.Exact
variable {V : Type*} [Fintype V]

abbrev Vec (V : Type*) := V → ℚ

def product (B : Mat V) (x y : Vec V) := x ⬝ᵥ (B *ᵥ y)

theorem symmetry {B : Mat V} (h : Bᵀ = B) (x y : Vec V) :
    product B x y = product B y x := by
  unfold product
  rw [dotProduct_mulVec,← mulVec_transpose,h,dotProduct_comm]

def schur (B : Mat V) (i : V) :=
  B - (B i i)⁻¹ • vecMulVec (B.row i) (B.row i)

omit [Fintype V] in
theorem schur_symm {B : Mat V} (h : Bᵀ = B) (i : V) : (schur B i)ᵀ = schur B i := by
  rw [schur,transpose_sub,transpose_smul,transpose_vecMulVec,h]

theorem schur_form (B : Mat V) (i : V) (x : Vec V) :
    product (schur B i) x x = product B x x - (B *ᵥ x) i ^ 2 / B i i := by
  rw [schur,product,sub_mulVec,dotProduct_sub,smul_mulVec,dotProduct_smul,smul_eq_mul]
  have e : vecMulVec (B.row i) (B.row i) *ᵥ x = (B *ᵥ x) i • B.row i := by
    funext j
    simp only [mulVec,dotProduct,vecMulVec,of_apply,Matrix.row,Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  rw [e,dotProduct_smul,smul_eq_mul,dotProduct_comm x (B.row i)]
  change _ - (B i i)⁻¹ * ((B *ᵥ x) i * (B *ᵥ x) i) = _
  rw [product,div_eq_mul_inv,sq,mul_comm _ (B i i)⁻¹]

def Positive (B : Mat V) := ∀ x : Vec V, x ≠ 0 → 0 < product B x x

def Supported (l : List V) (x : Vec V) := ∀ j, j ∉ l → x j = 0

def PositiveOn (B : Mat V) (l : List V) :=
  ∀ x : Vec V, Supported l x → x ≠ 0 → 0 < product B x x

variable [DecidableEq V]

def reducePos (B : Mat V) : List V → Bool
  | [] => true
  | i :: l => decide (0 < B i i) && reducePos (withEntries (schur B i) id) l

theorem complete_square {B : Mat V} (h : Bᵀ = B) {i : V} (hp : 0 < B i i)
    (x : Vec V) (t : ℚ) :
    product B (x + t • Pi.single i 1) (x + t • Pi.single i 1) =
    product (schur B i) x x + B i i * (t + (B *ᵥ x) i / B i i)^2 := by
  have e : x ⬝ᵥ (B *ᵥ Pi.single i 1) = (B *ᵥ x) i := by
    rw [dotProduct_mulVec,← mulVec_transpose,h,dotProduct_single,mul_one]
  rw [schur_form]
  simp only [product,mulVec_add,mulVec_smul,add_dotProduct,dotProduct_add,smul_dotProduct,
    dotProduct_smul,smul_eq_mul,e,single_dotProduct]
  rw [mulVec_single_one,show B.col i i = B i i from rfl]
  field_simp
  ring

theorem cons_iff {B : Mat V} (h : Bᵀ = B) (i : V) (l : List V) (hi : i ∉ l) :
    PositiveOn B (i :: l) ↔ 0 < B i i ∧ PositiveOn (schur B i) l := by
  let e : Vec V := Pi.single i 1
  have step (x : Vec V) (hx : Supported l x) (t : ℚ) : Supported (i::l) (x + t • e) := by
    intro j hj
    simp only [List.mem_cons,not_or] at hj
    simp [hx j hj.2,e,Pi.single_eq_of_ne hj.1]
  constructor
  · intro H
    have hp : 0 < B i i := by
      have he : Supported (i::l) e := by simpa using step 0 (fun _ _ => rfl) 1
      have hne : e ≠ 0 := fun he0 => by simpa [e] using congrFun he0 i
      simpa [product,e,single_dotProduct,mulVec_single_one,Matrix.col] using H e he hne
    refine ⟨hp,fun x hx hn => ?_⟩
    let t := -((B *ᵥ x) i / B i i)
    have ne : x + t • e ≠ 0 := by
      intro he
      have h0 : t = 0 := by simpa [e,hx i hi] using congrFun he i
      exact hn (by simpa [h0] using he)
    have hs := H _ (step x hx t) ne
    rw [show e = Pi.single i 1 from rfl,complete_square h hp] at hs
    simpa [t] using hs
  · rintro ⟨hp,H⟩ x hx hn
    let y := x - x i • e
    have hy : Supported l y := by
      intro j hj
      by_cases he : j = i
      · simp [y,e,he]
      · simp [y,e,Pi.single_eq_of_ne he,hx j (by simp [he,hj])]
    have he : y + x i • e = x := sub_add_cancel _ _
    by_cases hy0 : y = 0
    · have hi0 : x i ≠ 0 := fun hh => hn (by simpa [hy0,hh] using he.symm)
      conv_rhs => rw [← he]
      rw [hy0,show e = Pi.single i 1 from rfl,complete_square h hp]
      simpa [product] using mul_pos hp (sq_pos_of_ne_zero hi0)
    · conv_rhs => rw [← he]
      rw [show e = Pi.single i 1 from rfl,complete_square h hp]
      exact add_pos_of_pos_of_nonneg (H _ hy hy0) (mul_nonneg hp.le (sq_nonneg _))

theorem reducePos_iff (l : List V) (hn : l.Nodup) (B : Mat V) (h : Bᵀ = B) :
    reducePos B l = true ↔ PositiveOn B l := by
  induction l generalizing B with
  | nil =>
    refine iff_of_true rfl fun x hx hne => ?_
    exact (hne (funext fun j => hx j (by simp))).elim
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hn
    rw [reducePos,withEntries_eq,id_eq,Bool.and_eq_true,decide_eq_true_eq,
      cons_iff h i l hi,ih hl _ (schur_symm h i)]

def positive {J : Type*} [Fintype J] [LinearOrder J] (B : Mat J) : Bool :=
  reducePos B univ.sort

theorem positive_iff {J : Type*} [Fintype J] [LinearOrder J] {B : Mat J} (h : Bᵀ = B) :
    positive B = true ↔ Positive B := by
  rw [positive,reducePos_iff _ (sort_nodup _ _) _ h]
  simp [PositiveOn,Supported,Positive]

end A57.Hankel
