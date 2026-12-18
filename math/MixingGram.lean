import math.MixingCoordinates

/-!
# Finite rational tests for a basis and its image

A list of rational matrices can be checked for real linear independence
by a single rational Gram determinant, including the empty list.
Maximality in a given finite set has a one-column extension test.
-/

set_option autoImplicit false
namespace SpectralMixing.Layers.Exact
open Matrix Finset Submodule

variable {V I : Type*} [Fintype V] [DecidableEq I]

/-- Rational entries, viewed as real numbers only in the correctness proofs. -/
noncomputable def liftMatrix (A : Matrix V V ℚ) : Matrix V V ℝ := A.map (Rat.castHom ℝ)

omit [Fintype V] in
theorem lift_injective : Function.Injective (liftMatrix (V := V)) := by
  intro A B h
  ext u v
  exact Rat.cast_inj (α := ℝ) |>.mp (congrArg (fun M => M u v) h)

theorem lift_mul (A B : Matrix V V ℚ) :
    liftMatrix (A * B) = liftMatrix A * liftMatrix B := Matrix.map_mul

omit [Fintype V] in
theorem lift_sub (A B : Matrix V V ℚ) :
    liftMatrix (A - B) = liftMatrix A - liftMatrix B :=
  Matrix.map_sub _ (map_sub (Rat.castHom ℝ)) _ _

/-- The columns are the selected matrices, listed in vertex-pair coordinates. -/
def columns (Z : I → Matrix V V ℚ) (s : Finset I) : Matrix (V × V) (↥s) ℚ :=
  Matrix.of fun p k => Z k.val p.1 p.2

@[noinline] private def packRows {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) :
    Vector (Vector ℚ n) n := Vector.ofFn fun i => Vector.ofFn fun j => A i j

private def unpack {n : ℕ} (a : Vector (Vector ℚ n) n) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => a[i.val][j.val]

private theorem unpack_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) :
    unpack (packRows A) = A := by
  ext i j
  simp [packRows,unpack]

/-- Evaluate a finite square matrix once before using it. The result is
independent of the ordering of the internal array. -/
@[noinline] def withEntries {J α : Type*} [Fintype J] [DecidableEq J]
    (A : Matrix J J ℚ) (f : Matrix J J ℚ → α) : α :=
  Trunc.lift (fun e : J ≃ Fin (Fintype.card J) =>
    let rows := packRows (reindex e e A)
    f (reindex e.symm e.symm (unpack rows)))
    (by intros; simp [unpack_eq]) (Fintype.truncEquivFin J)

theorem withEntries_eq {J α : Type*} [Fintype J] [DecidableEq J] (A : Matrix J J ℚ)
    (f : Matrix J J ℚ → α) : withEntries A f = f A := by
  unfold withEntries
  induction Fintype.truncEquivFin J using Trunc.induction_on with
  | h e => simp [Trunc.lift_mk,unpack_eq]

/-- First-row expansion skipping zero entries. The empty determinant is one. -/
def rowDet : (n : ℕ) → Matrix (Fin n) (Fin n) ℚ → ℚ
  | 0, _ => 1
  | n+1, A => ∑ j : Fin (n+1), if A 0 j = 0 then 0 else
      (-1 : ℚ) ^ j.val * A 0 j * rowDet n (A.submatrix Fin.succ j.succAbove)

theorem rowDet_eq (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ) : rowDet n A = A.det := by
  induction n with
  | zero => rw [rowDet,Matrix.det_fin_zero]
  | succ n ih =>
    rw [rowDet,Matrix.det_succ_row_zero]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : A 0 j = 0 <;> simp [h,ih]

def exactDet {J : Type*} [Fintype J] [DecidableEq J] (A : Matrix J J ℚ) : ℚ :=
  Trunc.lift (fun e : J ≃ Fin (Fintype.card J) =>
    let rows := packRows (reindex e e A)
    rowDet _ (unpack rows))
    (by intros; simp [unpack_eq,rowDet_eq]) (Fintype.truncEquivFin J)

theorem exactDet_eq {J : Type*} [Fintype J] [DecidableEq J] (A : Matrix J J ℚ) :
    exactDet A = A.det := by
  unfold exactDet
  induction Fintype.truncEquivFin J using Trunc.induction_on with
  | h e => simp [Trunc.lift_mk,unpack_eq,rowDet_eq]

def gramDet (Z : I → Matrix V V ℚ) (s : Finset I) : ℚ :=
  exactDet ((columns Z s)ᵀ * columns Z s)

private def flatten (V : Type*) : Matrix V V ℝ →ₗ[ℝ] ((V × V) → ℝ) where
  toFun M p := M p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem det_cast {J : Type*} [Fintype J] [DecidableEq J] (A : Matrix J J ℚ) :
    A.det ≠ 0 ↔ (liftMatrix A).det ≠ 0 := by
  have eq : (A.det : ℝ) = (liftMatrix A).det := (Rat.castHom ℝ).map_det A
  rw [← eq,Ne,Ne,Rat.cast_eq_zero]

theorem gramDet_iff (Z : I → Matrix V V ℚ) (s : Finset I) :
    gramDet Z s ≠ 0 ↔ LinearIndepOn ℝ (liftMatrix ∘ Z) (↑s : Set I) := by
  let A := (columns Z s).map (Rat.castHom ℝ)
  have hf : Function.Injective (flatten V) := by
    intro X Y h
    ext i j
    exact congrFun h (i,j)
  have hA : liftMatrix ((columns Z s)ᵀ * columns Z s) = Aᵀ * A := by
    unfold liftMatrix A
    rw [Matrix.map_mul,Matrix.transpose_map]
  rw [gramDet,exactDet_eq,det_cast,hA,← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit,← Matrix.coe_mulVecLin,← LinearMap.ker_eq_bot,
    Matrix.ker_mulVecLin_transpose_mul_self,LinearMap.ker_eq_bot,
    Matrix.coe_mulVecLin,Matrix.mulVec_injective_iff]
  let v := fun k : ↥s => liftMatrix (Z k.val)
  change LinearIndependent ℝ (flatten V ∘ v) ↔ LinearIndependent ℝ v
  exact ⟨LinearIndependent.of_comp _,fun h => h.map' _ (LinearMap.ker_eq_bot.mpr hf)⟩

variable [Fintype I]

/-- No discarded generator can be appended while preserving independence. -/
def BasisTest (Z : I → Matrix V V ℚ) (s : Finset I) : Prop :=
  gramDet Z s ≠ 0 ∧ ∀ i, i ∉ s → gramDet Z (insert i s) = 0

instance (Z : I → Matrix V V ℚ) (s : Finset I) : Decidable (BasisTest Z s) := by
  unfold BasisTest
  infer_instance

omit [Fintype I] in
theorem basisTest_iff (Z : I → Matrix V V ℚ) (s : Finset I) :
    BasisTest Z s ↔ LinearIndepOn ℝ (liftMatrix ∘ Z) (↑s : Set I) ∧
      span ℝ ((liftMatrix ∘ Z) '' (↑s : Set I)) = span ℝ (Set.range (liftMatrix ∘ Z)) := by
  let f := liftMatrix ∘ Z
  rw [BasisTest,gramDet_iff]
  apply and_congr_right
  intro hi
  constructor
  · intro he
    apply le_antisymm (span_mono (Set.image_subset_range f _))
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    by_cases h : i ∈ s
    · exact subset_span ⟨i,h,rfl⟩
    · by_contra hn
      apply (gramDet_iff Z (insert i s)).mpr _ (he i h)
      rw [Finset.coe_insert,linearIndepOn_insert (show i ∉ (↑s : Set I) from h)]
      exact ⟨hi,hn⟩
  · intro he i h
    by_contra hn
    have hh := (gramDet_iff Z (insert i s)).mp hn
    rw [Finset.coe_insert,linearIndepOn_insert (show i ∉ (↑s : Set I) from h)] at hh
    exact hh.2 (by rw [he]; exact subset_span (Set.mem_range_self i))

theorem basis_exists (Z : I → Matrix V V ℚ) : ∃ s : Finset I, BasisTest Z s := by
  classical
  let f := liftMatrix ∘ Z
  obtain ⟨s,_,_,hs,hi⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty ℝ f) (Set.empty_subset (Set.univ : Set I))
  refine ⟨s.toFinset,(basisTest_iff Z _).mpr ?_⟩
  rw [Set.coe_toFinset]
  rw [Set.image_univ] at hs
  exact ⟨hi,le_antisymm (span_mono (Set.image_subset_range f _)) (span_le.mpr hs)⟩

omit [Fintype I] in
/-- A linear map is injective on a subspace if and only if the images
of the checked basis are independent. The input to each test is rational. -/
theorem image_iff {Z : I → Matrix V V ℚ} {s : Finset I} (hb : BasisTest Z s)
    (L : Matrix V V ℝ →ₗ[ℝ] Matrix V V ℝ) (Y : I → Matrix V V ℚ)
    (he : ∀ i, liftMatrix (Y i) = L (liftMatrix (Z i))) :
    gramDet Y s ≠ 0 ↔
      ∀ X ∈ span ℝ (Set.range (liftMatrix ∘ Z)), L X = 0 → X = 0 := by
  let f := fun k : ↥s => liftMatrix (Z k.val)
  obtain ⟨hi,hs⟩ := (basisTest_iff Z s).mp hb
  rw [Set.image_eq_range] at hs
  change span ℝ (Set.range f) = _ at hs
  have he' : liftMatrix ∘ Y = L ∘ (liftMatrix ∘ Z) := funext he
  rw [gramDet_iff,he',← hs]
  change LinearIndependent ℝ (L ∘ f) ↔ _
  constructor
  · intro hy X hx hX
    obtain ⟨c,rfl⟩ := (mem_span_range_iff_exists_fun ℝ).mp hx
    simp only [map_sum,map_smul] at hX
    have hc := (Fintype.linearIndependent_iff.mp hy) c hX
    simp [hc]
  · intro hl
    refine (show LinearIndependent ℝ f from hi).map_injOn L ?_
    intro X hx Y' hy eq
    apply sub_eq_zero.mp
    exact hl _ (Submodule.sub_mem _ hx hy) (by rw [map_sub,eq,sub_self])

end SpectralMixing.Layers.Exact
