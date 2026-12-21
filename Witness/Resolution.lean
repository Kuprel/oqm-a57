import Witness.FourTypes

/-!
# Four equal parts in a flat orthogonal basis

The transform on the vertex labels can be any real orthogonal matrix
whose entries have constant absolute value. The hypothesis is a block
matrix identity, with no spectral properties of the graph assumed.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Matrix Finset SpectralMixing

structure Flat (X : Type) [Fintype X] [DecidableEq X] where
  U : Matrix X X ℝ
  ortho : Uᵀ * U = 1
  weight : ℝ
  nonzero : weight ≠ 0
  constant : ∀ x u, U x u ^ 2 = weight

variable {X : Type} [Fintype X] [DecidableEq X]

structure Resolution (G : SimpleGraph (X × Part)) [DecidableRel G.Adj] where
  basis : Flat X
  block : X → Block
  action : ∀ x u i j, (∑ y, G.adjMatrix ℝ (x,i) (y,j) * basis.U y u) =
    basis.U x u * (block u).matrix i j
  good : ∀ u, (block u).Valid
  unique : Function.Injective fun u => (block u).key

namespace Resolution
variable {G : SimpleGraph (X × Part)} [DecidableRel G.Adj] (S : Resolution G)

def Q : Matrix (X × Part) (X × Part) ℝ :=
  .of fun x w => S.basis.U x.1 w.1 * (S.block w.1).mode.Q x.2 w.2

def energy (w : X × Part) := (S.block w.1).mode.energy w.2

theorem columns : S.Qᵀ * S.Q = 1 := by
  ext ⟨u,i⟩ ⟨v,j⟩
  rw [mul_apply,Fintype.sum_prod_type]
  have hp (x : X) : ∑ k, S.Qᵀ (u,i) (x,k) * S.Q (x,k) (v,j) =
      S.basis.U x u * S.basis.U x v *
        ((S.block u).mode.Qᵀ * (S.block v).mode.Q) i j := by
    rw [Matrix.mul_apply,mul_sum]
    exact sum_congr rfl fun k _ => by simp only [Q,transpose_apply,of_apply]; ring
  have he : ∑ x, S.basis.U x u * S.basis.U x v = (1 : Matrix X X ℝ) u v := by
    rw [← S.basis.ortho,Matrix.mul_apply]
    rfl
  simp only [hp,← sum_mul,he]
  by_cases huv : u = v
  · subst v
    rw [(S.block u).mode.cols]
    simp [one_apply]
  · simp [one_apply,huv]

theorem local_action (u : X) :
    (S.block u).matrix * (S.block u).mode.Q =
      (S.block u).mode.Q * diagonal (S.block u).mode.energy := by
  have he := congrArg (fun M => M * (S.block u).mode.Q) (S.block u).mode.decomp
  simpa only [Matrix.mul_assoc,(S.block u).mode.cols,mul_one] using he

theorem eigen : G.adjMatrix ℝ * S.Q = S.Q * diagonal S.energy := by
  ext ⟨x,i⟩ ⟨u,k⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type,sum_comm,mul_diagonal]
  have h : ∀ j, (∑ y, G.adjMatrix ℝ (x,i) (y,j) * S.Q (y,j) (u,k)) =
      S.basis.U x u * ((S.block u).matrix i j * (S.block u).mode.Q j k) := by
    intro j
    simp only [Q,of_apply,← mul_assoc,← sum_mul,S.action]
  simp only [h]
  rw [← mul_sum,← Matrix.mul_apply,S.local_action,Matrix.mul_diagonal]
  simp only [Q,of_apply,energy,mul_assoc]

def data : Modes (G.adjMatrix ℝ) where
  Q := S.Q
  energy := S.energy
  cols := S.columns
  rows := mul_eq_one_comm.mp S.columns
  decomp := by
    rw [← S.eigen,Matrix.mul_assoc,mul_eq_one_comm.mp S.columns,mul_one]

theorem simple : Function.Injective S.data.energy := by
  rintro ⟨u,i⟩ ⟨v,j⟩ he
  change (S.block u).mode.energy i = (S.block v).mode.energy j at he
  have hp := ((S.block u).minimal (S.good _) i).symm.trans
    ((congrArg (minpoly ℚ) he).trans ((S.block v).minimal (S.good _) j))
  have huv := S.unique (Block.key_of_poly hp)
  subst v
  rw [(S.block u).simple (S.good u) he]

theorem square (x w : X × Part) :
    S.data.Q x w ^ 2 = S.basis.weight * (S.block w.1).mode.Q x.2 w.2 ^ 2 := by
  simp only [data,Q,of_apply,mul_pow,S.basis.constant]

def proof (x₀ : X) : FourTypes G where
  data := S.data
  label := Prod.snd
  mark i := (x₀,i)
  section_mark _ := rfl
  simple := S.simple
  degree w := (S.block w.1).degree (S.good _) w.2
  profile x w := by
    rw [S.square,S.square,S.square,(S.block w.1).profile (S.good _) x.2 w.2]
    ring
  changes := by
    obtain ⟨i,hi⟩ := (S.block x₀).changes (S.good x₀)
    refine ⟨(x₀,i),?_⟩
    rw [S.square,S.square]
    exact fun e => hi (mul_left_cancel₀ S.basis.nonzero e)

end Resolution
end A57.Witness
end
