import A57.Hankel.Congruence
import A57.Boundary

/-!
# Projecting away a rational list of matrices

Remove one direction at a time, also projecting every remaining generator.
The zero direction has no effect. The resulting rational linear operator
has exactly the requested real kernel after extending scalars.
-/
set_option autoImplicit false
namespace A57.Hankel
open Matrix Finset SpectralMixing.Layers.Exact
variable {V : Type*} [Fintype V]

abbrev Mat (V : Type*) := Matrix V V ℚ

def inner {K : Type*} [Field K] (A B : Matrix V V K) : K :=
  ∑ p : V × V, A p.1 p.2 * B p.1 p.2

def cut (A B : Mat V) : Mat V := B - (inner A B / inner A A) • A

variable [DecidableEq V]

/-- Materialize each matrix before the next round of elimination. -/
def tabulate {I : Type*} (f : I → Mat V) : List I → List (Mat V)
  | [] => []
  | i :: l => withEntries (f i) (fun M => M :: tabulate f l)

theorem tabulate_eq {I : Type*} (f : I → Mat V) (l : List I) :
    tabulate f l = l.map f := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [tabulate,withEntries_eq,ih,List.map_cons]

def trim (A B : Mat V) : Mat V := cut A B

def remove : List (Mat V) → Mat V → Mat V
  | [], X => X
  | A :: L, X => withEntries (trim A X) (fun Y => remove (tabulate (trim A) L) Y)
termination_by L _ => L.length
decreasing_by simp [tabulate_eq]

noncomputable section
open Submodule

omit [Fintype V] [DecidableEq V] in
theorem lift_smul (r : ℚ) (A : Mat V) :
    liftMatrix (r • A) = (r : ℝ) • liftMatrix A := by
  ext i j
  simp [liftMatrix,Matrix.smul_apply]

omit [DecidableEq V] in
theorem lift_inner (A B : Mat V) :
    ((inner A B : ℚ) : ℝ) = inner (liftMatrix A) (liftMatrix B) := by
  simp [inner,liftMatrix]

omit [DecidableEq V] in
theorem nonzero {A : RealMat V} (ha : A ≠ 0) : inner A A ≠ 0 := by
  intro h
  have e := (sum_eq_zero_iff_of_nonneg (f := fun p : V × V => A p.1 p.2 * A p.1 p.2)
    (s := univ) (fun _ _ => mul_self_nonneg _)).mp h
  apply ha
  ext i j
  exact mul_self_eq_zero.mp (e (i,j) (mem_univ _))

def project (A : RealMat V) : RealMat V →ₗ[ℝ] RealMat V where
  toFun B := B - (inner A B / inner A A) • A
  map_add' B C := by
    simp only [inner,Matrix.add_apply,mul_add,sum_add_distrib,add_div,add_smul]
    abel
  map_smul' r B := by
    have he : inner A (r • B) = r * inner A B := by
      simp only [inner,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [he,mul_div_assoc,smul_sub,smul_smul]
    rfl

omit [DecidableEq V] in
theorem trim_cast (A B : Mat V) :
    liftMatrix (trim A B) = project (liftMatrix A) (liftMatrix B) := by
  simp only [trim,cut,lift_sub,lift_smul,Rat.cast_div,lift_inner]
  rfl

omit [DecidableEq V] in
theorem erase (A : RealMat V) : project A A = 0 := by
  by_cases ha : A = 0
  · rw [ha,map_zero]
  change A - _ • A = 0
  rw [div_self (nonzero ha),one_smul,sub_self]

omit [DecidableEq V] in
theorem project_iff (A X : RealMat V) (s : Set (RealMat V)) :
    project A X ∈ span ℝ (project A '' s) ↔ X ∈ span ℝ (insert A s) := by
  rw [span_image,Submodule.mem_map,mem_span_insert]
  constructor
  · rintro ⟨Y,hy,he⟩
    have h : project A (X-Y) = 0 := by rw [map_sub,he,sub_self]
    change (X-Y) - (inner A (X-Y) / inner A A) • A = 0 at h
    exact ⟨_,Y,hy,sub_eq_iff_eq_add.mp (sub_eq_zero.mp h)⟩
  · rintro ⟨r,Y,hy,rfl⟩
    exact ⟨Y,hy,by rw [map_add,map_smul,erase,smul_zero,zero_add]⟩

def lifted (L : List (Mat V)) : Set (RealMat V) := liftMatrix '' {a | a ∈ L}

theorem kernel (L : List (Mat V)) :
    ∃ P : RealMat V →ₗ[ℝ] RealMat V,
      (∀ A, liftMatrix (remove L A) = P (liftMatrix A)) ∧
      ∀ X, P X = 0 ↔ X ∈ span ℝ (lifted L) := by
  match L with
  | [] =>
    refine ⟨LinearMap.id,fun A => by rw [remove]; rfl,fun X => ?_⟩
    simp [lifted]
  | A :: L =>
    obtain ⟨P,hp,hk⟩ := kernel (L.map (trim A))
    refine ⟨P.comp (project (liftMatrix A)),fun B => ?_,fun X => ?_⟩
    · rw [remove,withEntries_eq,tabulate_eq,hp,trim_cast,LinearMap.comp_apply]
    · have cons : lifted (A :: L) = insert (liftMatrix A) (lifted L) := by
        rw [lifted,lifted,← Set.image_insert_eq]
        simp [Set.ext_iff]
      have hmap : lifted (L.map (trim A)) = project (liftMatrix A) '' lifted L := by
        ext x
        simp [lifted,trim_cast]
      rw [LinearMap.comp_apply,hk,cons,hmap,project_iff]
termination_by L.length
decreasing_by simp

end
end A57.Hankel
