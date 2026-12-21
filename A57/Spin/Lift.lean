import A57.Spin.Layout

/-!
# Lifting each panel to the full adjacency matrix
-/
set_option autoImplicit false
noncomputable section
namespace A57.Spin
open Finset Matrix
open scoped Classical

open SpectralMixing A57.Witness
variable {l : ℕ} {X : Type} [Fintype X] [DecidableEq X]

namespace Layout
variable (L : Layout X l)

def Q : Matrix (Spot X l) (Spot X l) ℝ :=
  .of fun x w => L.basis.U x.1 w.1 * (L.panel w.1).vector x.2 w.2

def energy (w : Spot X l) := Panel.energy (L.offset w.1) (L.panel w.1) w.2

theorem injective : Function.Injective L.energy := L.separate

theorem total (x : X) (v : Side l) (g : Spot X l → ℝ) :
    (∑ y, L.matrix (x,v) y * g y) = (∑ y, L.inside x y * g (y,v)) +
      ∑ i, ∑ b, ∑ y, L.cross v i b x y * g (y,hop v.1 i,b) := by
  rw [Fintype.sum_prod_type]
  simp only [matrix,of_apply,add_mul,sum_add_distrib,sum_mul,ite_mul,zero_mul]
  congr 1
  · simp
  · simp_rw [show ∀ y : X, (∑ w : Side l, ∑ i, if w.1 = hop v.1 i then
        L.cross v i w.2 x y * g (y,w) else 0) =
        ∑ i, ∑ b, L.cross v i b x y * g (y,hop v.1 i,b) by
          intro y
          rw [sum_comm]
          refine sum_congr rfl fun i _ => ?_
          rw [Fintype.sum_prod_type]
          simp]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm

theorem eigen : L.matrix * L.Q = L.Q * diagonal L.energy := by
  ext ⟨x,v⟩ ⟨u,t⟩
  rw [Matrix.mul_apply,mul_diagonal,L.total x v (fun y => L.Q y (u,t))]
  have h (i : Dir l) (b : Bool) : (∑ y, L.cross v i b x y * L.Q (y,hop v.1 i,b) (u,t)) =
      L.basis.U x u * ((L.panel u).coeff v i b * (L.panel u).vector (hop v.1 i,b) t) := by
    simp only [Q,of_apply,← mul_assoc,← sum_mul,L.matching]
  simp only [h,← mul_sum]
  simp only [Q,of_apply,energy]
  rw [show (∑ y, L.inside x y * (L.basis.U y u * (L.panel u).vector v t)) =
        L.basis.U x u * (L.offset u * (L.panel u).vector v t) by
          simp only [← mul_assoc,← sum_mul,L.equation],
    ← mul_add,Panel.eigen]
  ring

theorem norm (w : Spot X l) : (L.Qᵀ * L.Q) w w = 1 := by
  rcases w with ⟨u,t⟩
  have hu : ∑ x, L.basis.U x u ^ 2 = 1 := by
    have h := congrArg (fun M => M u u) L.basis.ortho
    simpa [Matrix.mul_apply,sq] using h
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [transpose_apply,Q,of_apply,← sq,mul_pow,← mul_sum,Panel.norm,mul_one,hu]

theorem exchange :
    diagonal L.energy * (L.Qᵀ * L.Q) = (L.Qᵀ * L.Q) * diagonal L.energy := by
  have ht : L.matrixᵀ = L.matrix := by
    ext v w
    exact L.symmetric_matrix w v
  have he := congrArg Matrix.transpose L.eigen
  rw [transpose_mul,ht,transpose_mul,diagonal_transpose] at he
  rw [← Matrix.mul_assoc,← he,Matrix.mul_assoc,L.eigen,Matrix.mul_assoc]

theorem orthogonal : L.Qᵀ * L.Q = 1 := by
  ext i j
  by_cases he : i = j
  · subst j
    rw [L.norm,one_apply,if_pos rfl]
  rw [one_apply,if_neg he]
  have h := congrArg (fun M => M i j) L.exchange
  simp only [diagonal_mul,mul_diagonal] at h
  have hz : (L.energy i - L.energy j) * (L.Qᵀ * L.Q) i j = 0 := by
    rw [sub_mul,h,mul_comm,sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (fun e => he (L.injective e)))

def data [DecidableRel L.graph.Adj] : Modes (L.graph.adjMatrix ℝ) where
  Q := L.Q
  energy := L.energy
  cols := L.orthogonal
  rows := mul_eq_one_comm.mp L.orthogonal
  decomp := by
    rw [← L.eigen,Matrix.mul_assoc,mul_eq_one_comm.mp L.orthogonal,mul_one,L.adj]

end Layout

end A57.Spin
end
