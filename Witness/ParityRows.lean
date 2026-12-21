import Witness.Jordan
import Mathlib.Data.Fintype.Option

/-!
# The row supports of the Jordan–Wigner matrices

In a row, exactly one nonzero entry belongs to each parity class of
columns. The same holds for transposes. We also keep an ordinary Walsh
matrix on the same space, starting at order one.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness.Jordan
open Matrix Finset
open scoped Kronecker
variable {V J : Type}

def Signs (M : Mat V) : Prop := ∀ x y, |M x y| = 1

def Sparse (c : V → Bool) (M : Mat V) : Prop :=
  ∀ x b, ∃ y, c y = b ∧ |M x y| = 1 ∧ ∀ z, c z = b → z ≠ y → M x z = 0

def colour (c : V → Bool) (z : Bool × V) : Bool := z.1 ^^ c z.2

theorem sparse_first [DecidableEq V] (c : V → Bool) {R : Mat Bool} (h : Signs R) :
    Sparse (colour c) (R ⊗ₖ (1 : Mat V)) := by
  rintro ⟨u,x⟩ b
  refine ⟨(b ^^ c x,x),by simp [colour],?_,?_⟩
  · simp [kroneckerMap_apply,one_apply,h u]
  · rintro ⟨a,y⟩ he hn
    by_cases e : x = y
    · subst y
      have ha : a = (b ^^ c x) := by
        change (a ^^ c x) = b at he
        rw [← he]
        simp
      exact (hn (by rw [ha])).elim
    · simp [kroneckerMap_apply,one_apply,e]

theorem sparse_later {c : V → Bool} {A : Mat V} (h : Sparse c A) :
    Sparse (colour c) (flip ⊗ₖ A) := by
  rintro ⟨u,x⟩ b
  obtain ⟨y,hy,hy',he⟩ := h x ((!u) ^^ b)
  refine ⟨(!u,y),by simp [colour,hy],?_,?_⟩
  · cases u <;> simp [kroneckerMap_apply,flip,hy']
  · rintro ⟨a,z⟩ hz hn
    by_cases ha : a = u
    · simp [kroneckerMap_apply,flip,ha]
    have e : a = !u := by cases a <;> cases u <;> simp_all
    subst a
    have hw : c z = ((!u) ^^ b) := by
      change ((!u) ^^ c z) = b at hz
      rw [← hz]
      simp
    have ne : z ≠ y := fun h => hn (by rw [h])
    simp [kroneckerMap_apply,he z hw ne]

theorem core_sign : Signs core := by
  intro i j
  cases j <;> simp [core]

def W : Mat Bool := .of fun i j => if i && j then -1 else 1
theorem signsW : Signs W := by
  intro i j
  cases i <;> cases j <;> simp [W]

theorem symmW : Wᵀ = W := by
  ext i j
  simp [W,and_comm]

theorem squareW : W * W = (2 : ℝ) • (1 : Mat Bool) := by
  ext i j
  cases i <;> cases j <;> norm_num [mul_apply,one_apply,W,Fintype.sum_bool]

variable [Fintype V] [DecidableEq V]

structure System (J V : Type) [Fintype V] [DecidableEq V] where
  D : J → Mat V
  laws : Relations D
  c : V → Bool
  sparse : ∀ i, Sparse c (D i)
  sparseT : ∀ i, Sparse c (D i)ᵀ
  B : Mat V
  sign : Signs B
  ortho : B * Bᵀ = (Fintype.card V : ℝ) • (1 : Mat V)

namespace System

def nil : System PEmpty Unit where
  D i := i.elim
  laws := ⟨fun i => i.elim,fun i => i.elim,fun i => i.elim,fun i => i.elim⟩
  c _ := false
  sparse i := i.elim
  sparseT i := i.elim
  B := 1
  sign i j := by cases i; cases j; simp
  ortho := by simp

def next (A : System J V) : System (Option J) (Bool × V) where
  D := step A.D
  laws := extend A.laws
  c := colour A.c
  sparse
    | none => sparse_first A.c core_sign
    | some i => sparse_later (A.sparse i)
  sparseT := by
    intro i
    cases i with
    | none =>
      rw [step,transpose_pair,transpose_one]
      exact sparse_first A.c (fun x y => core_sign y x)
    | some i =>
      rw [step,transpose_pair,flipT]
      exact sparse_later (A.sparseT i)
  B := W ⊗ₖ A.B
  sign x y := by simp [kroneckerMap_apply,abs_mul,signsW _ _,A.sign _ _]
  ortho := by
    rw [transpose_pair,symmW,← mul_kronecker_mul,squareW,A.ortho,smul_kronecker,kronecker_smul,
      one_kronecker_one,smul_smul,Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]

def relabel {K : Type} (A : System J V) (e : K ≃ J) : System K V where
  D i := A.D (e i)
  laws := ⟨fun _ => A.laws.nil _,fun _ => A.laws.norm _,
    fun _ _ h => A.laws.pair _ _ (e.injective.ne h),
    fun _ _ h => A.laws.dual _ _ (e.injective.ne h)⟩
  c := A.c
  sparse _ := A.sparse _
  sparseT _ := A.sparseT _
  B := A.B
  sign := A.sign
  ortho := A.ortho

def Exists (J : Type) [Fintype J] : Prop :=
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V), Nonempty (System J V) ∧
      Fintype.card V = 2^(Fintype.card J)

theorem exists_system (J : Type) [Fintype J] : Exists J := by
  refine Fintype.induction_empty_option (P := Exists) (fun X Y _ e ih => ?_) ?_
    (fun K _ ih => ?_) J
  · let _ := Fintype.ofEquiv Y e.symm
    obtain ⟨Z,_,_,⟨A⟩,h⟩ := ih
    exact ⟨Z,inferInstance,inferInstance,⟨A.relabel e.symm⟩,by rw [h,Fintype.card_congr e]⟩
  · exact ⟨Unit,inferInstance,inferInstance,⟨nil⟩,by simp⟩
  · obtain ⟨Z,_,_,⟨A⟩,h⟩ := ih
    exact ⟨Bool × Z,inferInstance,inferInstance,⟨A.next⟩,by simp [h,pow_succ']⟩

end System
end A57.Witness.Jordan
end
