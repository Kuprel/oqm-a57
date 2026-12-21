import A57.Hankel.Weight

/-!
# A change from moment coordinates to vertex coordinates

X has the chosen independent walk columns. F is its inverse. The two
integral forms transform by congruence and the shift by similarity.
-/
set_option autoImplicit false
namespace A57.Hankel
open Matrix Finset A57.Boundary SpectralMixing.Layers.Exact

variable {V : Type*} [Fintype V] [DecidableEq V]

def seed (q : Bool → V) : Port → Vec V
  | none => 1
  | some b => Pi.single (q b) 1

def columns (M : Mat V) (q : Bool → V) (p : Pivots V) : Mat V :=
  Matrix.of fun i j => (M ^ (p j).2.val) i (q (p j).1)

omit [DecidableEq V] in
theorem transform (X M : Mat V) (x y : Vec V) :
    product (Xᵀ * M * X) x y = product M (X *ᵥ x) (X *ᵥ y) := by
  unfold product
  rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]

omit [DecidableEq V] in
theorem metric_value (X : Mat V) (x y : Vec V) :
    product (Xᵀ * X) x y = (X *ᵥ x) ⬝ᵥ (X *ᵥ y) := by
  rw [product,← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]

structure Model (S : Space V) (M : Mat V) (q : Bool → V) (X F : Mat V) : Prop where
  left : F * X = 1
  metric : Xᵀ * X = S.B
  shifted : Xᵀ * M * X = S.C
  start : ∀ u, X *ᵥ S.port u = seed q u

namespace Model
variable {S : Space V} {M X F : Mat V} {q : Bool → V}
  (D : Model S M q X F)
include D

theorem right : X * F = 1 := mul_eq_one_comm.mp D.left

theorem undo (x : Vec V) : F *ᵥ (X *ᵥ x) = x := by
  rw [mulVec_mulVec,D.left,one_mulVec]

theorem label (b : Bool) : X *ᵥ S.mark b = Pi.single (q b) 1 := D.start (some b)

theorem total : X *ᵥ S.total = 1 := D.start none

theorem vertex (u : V) : X *ᵥ F.col u = Pi.single u 1 := by
  rw [← mulVec_single_one,mulVec_mulVec,D.right,one_mulVec]

theorem to_column (x : Vec V) (u : V) (h : X *ᵥ x = Pi.single u 1) : F.col u = x := by
  rw [← mulVec_single_one,← h,D.undo]

theorem col_entry (u v : V) : product S.C (F.col u) (F.col v) = M u v := by
  rw [← D.shifted,transform,D.vertex,D.vertex,product,mulVec_single_one,single_dotProduct,one_mul]
  rfl

theorem basis (u v : V) :
    product S.B (F.col u) (F.col v) = if u = v then 1 else 0 := by
  rw [← D.metric,metric_value,D.vertex,D.vertex,single_dotProduct,one_mul]
  by_cases e : u = v <;> simp [e]

theorem coord (u : V) : S.B *ᵥ F.col u = X.row u := by
  rw [← D.metric,← mulVec_mulVec,D.vertex,mulVec_single_one,col_transpose]

theorem shift (hT : S.B * S.T = S.C) : X * S.T = M * X := by
  have eq : Xᵀ * (X * S.T) = Xᵀ * (M * X) := by
    rw [← Matrix.mul_assoc,D.metric,hT,← Matrix.mul_assoc,D.shifted]
  have h := congrArg (Fᵀ * ·) eq
  rwa [← Matrix.mul_assoc,← Matrix.mul_assoc Fᵀ,← transpose_mul,D.right,transpose_one,
    one_mul,one_mul] at h

theorem power (hT : S.B * S.T = S.C) (k : ℕ) : X * S.T^k = M^k * X := by
  induction k with
  | zero => rw [pow_zero,pow_zero,one_mul,Matrix.mul_one]
  | succ k ih =>
    rw [pow_succ,pow_succ,← Matrix.mul_assoc,ih,Matrix.mul_assoc,D.shift hT,Matrix.mul_assoc]

theorem trace (hT : S.B * S.T = S.C) : S.T.trace = M.trace := by
  calc
    _ = (F * (X * S.T)).trace := by rw [← Matrix.mul_assoc,D.left,one_mul]
    _ = _ := by rw [D.shift hT,trace_mul_comm,Matrix.mul_assoc,D.right,Matrix.mul_one]

theorem square (hT : S.B * S.T = S.C) : (S.T*S.T).trace = (M*M).trace := by
  calc
    _ = (F * (X * S.T^2)).trace := by rw [← Matrix.mul_assoc,D.left,one_mul,sq]
    _ = _ := by rw [D.power hT,trace_mul_comm,Matrix.mul_assoc,D.right,Matrix.mul_one,sq]

theorem sum :
    product S.C S.total S.total = ∑ u, ∑ v, M u v := by
  rw [← D.shifted,transform,D.total]
  simp [product,mulVec,dotProduct]

end Model
end A57.Hankel
