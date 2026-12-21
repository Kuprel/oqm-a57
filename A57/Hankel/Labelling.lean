import A57.Hankel.Realization

/-!
# Giving names to all the vectors of a full shell

The columns of F are the selected vectors, in vertex order. Both the
matrix and the names of the marked vertices can now be read off.
-/
set_option autoImplicit false
namespace A57.Hankel
open Matrix Finset A57.Boundary SpectralMixing.Layers.Exact

variable {V : Type*} [Fintype V] [LinearOrder V]

omit [LinearOrder V] in
theorem gram_entry (F B : Mat V) (i j : V) :
    (Fᵀ * B * F) i j = product B (F.col i) (F.col j) := by
  rw [Matrix.mul_assoc]
  rfl

abbrev Choices (S : Space V) (w : Word V) (p : Pivots V) :=
  (U : ↥(S.hits w p)) × (V ≃ ↥(S.shell p U.val))

namespace Choices
variable {S : Space V} {w : Word V} {p : Pivots V} (a : Choices S w p)

include a in
theorem valid : S.Valid w p := (Space.accepted.mp a.1.property).1
theorem used : a.1.val ⊆ S.keys p := (Space.accepted.mp a.1.property).2.1
theorem good : S.Good p a.1.val := (Space.accepted.mp a.1.property).2.2

def F : Mat V := Matrix.of fun i j => (a.2 j).val i

def X := a.Fᵀ * S.B

def M := a.Fᵀ * S.C * a.F

def q (b : Bool) := a.2.symm ⟨S.mark b,a.good.2.1 b⟩

theorem col (i : V) : a.F.col i = (a.2 i).val := rfl

theorem mem (i : V) : a.F.col i ∈ S.shell p a.1.val := (a.2 i).property

theorem label (b : Bool) : a.F.col (a.q b) = S.mark b := by
  rw [col,q,Equiv.apply_symm_apply]

theorem right : a.X * a.F = 1 := by
  ext i j
  rw [X,gram_entry,(Space.pair a.valid a.good.1 (a.mem i) (a.mem j)).1,Matrix.one_apply]
  simp only [col,Subtype.val_inj,Equiv.apply_eq_iff_eq]

theorem left : a.F * a.X = 1 := mul_eq_one_comm.mp a.right

theorem metric : a.Xᵀ * a.X = S.B := by
  calc
    _ = (S.B * a.F) * a.X := by
      rw [show a.Xᵀ = S.B * a.F by rw [X,transpose_mul,transpose_transpose,a.valid.symmetric]]
    _ = _ := by rw [Matrix.mul_assoc,a.left,Matrix.mul_one]

theorem shifted : a.Xᵀ * a.M * a.X = S.C := by
  rw [M,← Matrix.mul_assoc,← Matrix.mul_assoc,← transpose_mul,a.left,transpose_one,one_mul,
    Matrix.mul_assoc,a.left,Matrix.mul_one]

theorem start (u : Port) : a.X *ᵥ S.port u = seed a.q u := by
  cases u with
  | some b =>
    change a.X *ᵥ S.mark b = _
    rw [← a.label,← mulVec_single_one,mulVec_mulVec,a.right,one_mulVec,seed]
  | none =>
    change (a.Fᵀ * S.B) *ᵥ S.total = 1
    rw [← mulVec_mulVec]
    funext i
    change product S.B (a.F.col i) S.total = 1
    rw [symmetry a.valid.symmetric]
    exact (Space.eligible (a.mem i)).2.2.2.1

theorem model : Model S a.M a.q a.X a.F := ⟨a.left,a.metric,a.shifted,a.start⟩

theorem whole : integralMatrix a.M := by
  intro i j
  rw [M,gram_entry]
  exact (Space.pair a.valid a.good.1 (a.mem i) (a.mem j)).2

theorem symmetric : a.Mᵀ = a.M := by
  rw [M,transpose_mul,transpose_mul,transpose_transpose,a.valid.shifted,Matrix.mul_assoc]

theorem segment : Segment S a.F :=
  ⟨a.valid.distinct,fun i => (Space.eligible (a.mem i)).2.2.2.2⟩

noncomputable def output : Pair V := (liftMatrix a.M,a.q)

theorem produces : a.output ∈ marked (decode w) :=
  a.model.realize a.valid a.whole a.symmetric a.segment

end Choices
end A57.Hankel
