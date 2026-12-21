import A57.Hankel.Fractions
import A57.Hankel.Profiles

/-!
# A rational space from a choice of walk columns

At each moment word choose n columns from the first n steps of the
two marks. Their ordinary and shifted Gram matrices have integer
entries. Everything else is obtained by solving rational systems.
-/
set_option autoImplicit false
namespace A57.Hankel
open Matrix Finset A57.Boundary SpectralMixing.Layers.Exact
variable {V : Type*} [Fintype V]

abbrev Pivots (V : Type*) [Fintype V] := V → Probe V

def read (w : Word V) (k : Index V) (p q : Port) : ℚ := (w k p q).val

def degree (x y : Probe V) (shift : Bool) : Index V :=
  ⟨x.2.val + y.2.val + shift.toNat, by
    have hx := x.2.isLt
    have hy := y.2.isLt
    cases shift <;> simp <;> omega⟩

def form (w : Word V) (p : Pivots V) (shift : Bool) : Mat V :=
  Matrix.of fun i j =>
    read w (degree (p i) (p j) shift) (some (p i).1) (some (p j).1)

def rhs (w : Word V) (p : Pivots V) (q : Port) : Vec V :=
  fun i => read w ⟨(p i).2.val,by have := (p i).2.isLt; omega⟩ (some (p i).1) q

structure Space (V : Type*) where
  B : Mat V
  C : Mat V
  T : Mat V
  port : Port → Vec V

theorem integral_form (w : Word V) (p : Pivots V) (s : Bool) :
    integralMatrix (form w p s) := by
  intro i j
  simp [form,read,Whole]

variable [DecidableEq V]

/-- Store a rational vector once before giving it to a computation.
The internal indexing has no effect on the result. -/
@[noinline] def withVec {α : Type*} (x : Vec V) (f : Vec V → α) : α :=
  Trunc.lift (fun e : V ≃ Fin (Fintype.card V) =>
    let v := Vector.ofFn (x ∘ e.symm)
    f (fun i => v[(e i).val]))
    (by intros; apply congrArg f; funext i; simp) (Fintype.truncEquivFin V)

theorem withVec_eq {α : Type*} (x : Vec V) (f : Vec V → α) : withVec x f = f x := by
  unfold withVec
  induction Fintype.truncEquivFin V using Trunc.induction_on with
  | h e => rw [Trunc.lift_mk]; apply congrArg f; funext i; simp

def iterate (T : Mat V) (x : Vec V) : ℕ → Vec V
  | 0 => x
  | k+1 => withVec (T *ᵥ x) (fun y => iterate T y k)

theorem iterate_eq (T : Mat V) (x : Vec V) (k : ℕ) : iterate T x k = T^k *ᵥ x := by
  induction k generalizing x with
  | zero => rw [iterate,pow_zero,one_mulVec]
  | succ k ih => rw [iterate,withVec_eq,ih,mulVec_mulVec,pow_succ]

def solve (B : Mat V) (x : Vec V) : Vec V :=
  (exactDet B)⁻¹ • fun i => exactDet (B.updateCol i x)

def solveColumns (B C : Mat V) : Mat V :=
  Matrix.of fun i j => solve B (C.col j) i

def space (w : Word V) (p : Pivots V) : Space V :=
  let B := form w p false
  let C := form w p true
  ⟨B,C,solveColumns B C,fun q => solve B (rhs w p q)⟩

def cached (S : Space V) : Space V :=
  withEntries S.B fun B => withEntries S.C fun C => withEntries S.T fun T =>
  withVec (S.port none) fun j => withVec (S.port (some false)) fun a =>
  withVec (S.port (some true)) fun b =>
    ⟨B,C,T,fun | none => j | some false => a | some true => b⟩

theorem cached_eq (S : Space V) : cached S = S := by
  simp only [cached,withEntries_eq,withVec_eq]
  cases S
  congr 1
  funext q
  rcases q with _|(_|_) <;> rfl

theorem solve_eq {B : Mat V} (h : B.det ≠ 0) (x : Vec V) :
    B *ᵥ solve B x = x := by
  have he : solve B x = B.det⁻¹ • B.cramer x := by
    funext i
    simp [solve,exactDet_eq,Matrix.cramer_apply]
  rw [he,mulVec_smul,Matrix.mulVec_cramer,inv_smul_smul₀ h]

theorem solve_unique {B : Mat V} (h : B.det ≠ 0) (x : Vec V) :
    solve B (B *ᵥ x) = x := by
  have hu : IsUnit B := by rwa [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  exact mulVec_injective_of_isUnit hu (solve_eq h _)

theorem solve_matrix {B : Mat V} (h : B.det ≠ 0) (C : Mat V) :
    B * solveColumns B C = C := by
  ext i j
  exact congrFun (solve_eq h (C.col j)) i

theorem solve_space {w : Word V} {p : Pivots V} (h : (form w p false).det ≠ 0) :
    (space w p).B * (space w p).T = (space w p).C := solve_matrix h _

theorem solve_port {w : Word V} {p : Pivots V} (h : (form w p false).det ≠ 0) (q : Port) :
    (space w p).B *ᵥ (space w p).port q = rhs w p q := solve_eq h _

end A57.Hankel
