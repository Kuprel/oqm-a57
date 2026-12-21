import A57.TwoLayer.Graph

/-!
# Orthogonal diagonalization on the two sides
-/
set_option autoImplicit false
noncomputable section
namespace A57.TwoLayer
open Finset Matrix
open scoped Classical

open SpectralMixing A57.Witness A57.Witness.Word A57.Witness.Double
variable {X : Type} [Fintype X] [DecidableEq X]

namespace Board
variable (P : Board X)

def Q : Matrix (Vertex X) (Vertex X) ℝ :=
  .of fun x w => P.F.basis.U x.1 w.1 * (P.modesAt w.1).Q x.2 w.2

def energy (w : Vertex X) := (P.modesAt w.1).energy w.2

theorem columns : P.Qᵀ * P.Q = 1 := by
  ext ⟨u,i⟩ ⟨v,j⟩
  rw [mul_apply,Fintype.sum_prod_type]
  have hp (x : X) : ∑ k, P.Qᵀ (u,i) (x,k) * P.Q (x,k) (v,j) =
      P.F.basis.U x u * P.F.basis.U x v *
        ((P.modesAt u).Qᵀ * (P.modesAt v).Q) i j := by
    rw [Matrix.mul_apply,mul_sum]
    exact sum_congr rfl fun k _ => by simp only [Q,transpose_apply,of_apply]; ring
  have he : ∑ x, P.F.basis.U x u * P.F.basis.U x v = (1 : Matrix X X ℝ) u v := by
    rw [← P.F.basis.ortho,Matrix.mul_apply]
    rfl
  simp only [hp,← sum_mul,he]
  by_cases huv : u = v
  · subst v
    rw [(P.modesAt u).cols]
    simp [one_apply]
  · simp [one_apply,huv]

theorem local_action (u : X) :
    P.block u * (P.modesAt u).Q =
      (P.modesAt u).Q * diagonal (P.modesAt u).energy := by
  have he := congrArg (fun M => M * (P.modesAt u).Q) (P.modesAt u).decomp
  simpa only [Matrix.mul_assoc,(P.modesAt u).cols,mul_one] using he

theorem eigen : P.matrix * P.Q = P.Q * diagonal P.energy := by
  ext ⟨x,i⟩ ⟨u,k⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type,sum_comm,mul_diagonal]
  have h (j) : (∑ y, P.matrix (x,i) (y,j) * P.Q (y,j) (u,k)) =
      P.F.basis.U x u * (P.block u i j * (P.modesAt u).Q j k) := by
    simp only [Q,of_apply,← mul_assoc,← sum_mul,P.acts]
  simp only [h]
  rw [← mul_sum,← Matrix.mul_apply,P.local_action,Matrix.mul_diagonal]
  simp only [Q,of_apply,energy,mul_assoc]

def data [DecidableRel P.graph.Adj] : Modes (P.graph.adjMatrix ℝ) where
  Q := P.Q
  energy := P.energy
  cols := P.columns
  rows := mul_eq_one_comm.mp P.columns
  decomp := by rw [← P.eigen,Matrix.mul_assoc,mul_eq_one_comm.mp P.columns,mul_one,P.adjacency]

theorem entry_square (x i : Vertex X) :
    P.Q x i ^ 2 = P.F.basis.weight * (P.modesAt i.1).Q x.2 i.2 ^ 2 := by
  simp only [Q,of_apply,mul_pow,P.F.basis.constant]

end Board

end A57.TwoLayer
end
