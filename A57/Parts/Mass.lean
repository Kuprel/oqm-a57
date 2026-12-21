import A57.Parts.Color

/-!
# An eigenvector equation in vertex coordinates
-/
set_option autoImplicit false
noncomputable section
namespace A57.Parts
open Finset Matrix
open scoped Classical

open SpectralMixing SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : Modes (G.adjMatrix ℝ)}
  {Y : Finset V} {i j u v : V}

theorem eigen (D : Modes (G.adjMatrix ℝ)) (u i : V) :
    (∑ x, if G.Adj u x then D.Q x i else 0) = D.energy i * D.Q u i := by
  have h : G.adjMatrix ℝ * D.Q = D.Q * diagonal D.energy := by
    refine (congrArg (fun M : Matrix V V ℝ => M * D.Q) D.decomp).trans ?_
    simp only [Matrix.mul_assoc,D.cols,Matrix.mul_one]
  have he := congrArg (fun M : Matrix V V ℝ => M u i) h
  simpa only [Matrix.mul_apply,adjMatrix_apply,ite_mul,one_mul,zero_mul,
    Matrix.diagonal_apply,mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true,
    mul_comm (D.Q u i)] using he

end A57.Parts
end
