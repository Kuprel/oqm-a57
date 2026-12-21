import A57.TwoLayer.Modes

/-!
# Simple irrational roots in every block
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

def record (u : X) := key (P.a u) (P.b u) (P.h u)

theorem delta (u : X) : ¬IsSquare (P.record u).2 :=
  nonsquare (P.odd u).1 (P.odd u).2

theorem equation (u : X) (i : Side) :
    (2*(P.modesAt u).energy i - ((P.record u).1:ℝ))^2 = ((P.record u).2:ℝ) := by
  unfold record A57.TwoLayer.key
  dsimp
  rw [Int.cast_add (m := (P.h u)^2),Int.cast_pow,Int.cast_pow]
  exact pair_eq _ _ _ _

theorem distinct (u : X) : Function.Injective (P.modesAt u).energy := by
  let M := P.modesAt u
  have he : M.energy 0 ≠ M.energy 1 := by
    intro ht
    have ha : P.block u 0 1 = 0 := by
      have h := congrArg (fun A : Matrix Side Side ℝ => A 0 1) M.decomp
      have h' := congrArg (fun A : Matrix Side Side ℝ => A 0 1) M.rows
      simp [Matrix.mul_apply,Matrix.diagonal_apply,Fin.sum_univ_two,ht] at h h'
      linear_combination h + M.energy 1*h'
    simp [block,entries] at ha
    have := (P.odd u).1
    omega
  intro i j h
  change M.energy i = M.energy j at h
  fin_cases i <;> fin_cases j <;> simp_all

theorem full (u : X) (i j : Side) : (P.modesAt u).Q i j ≠ 0 := by
  let M := P.modesAt u
  have hn : (P.b u:ℝ) ≠ 0 := by
    have := (P.odd u).1
    exact_mod_cast (by omega : P.b u ≠ 0)
  have right := M.power_left 0 j 1
  have left := M.power_left 1 j 1
  have hs := M.norm_sq j
  simp [Fin.sum_univ_two,block,entries] at right left hs
  change M.Q i j ≠ 0
  intro hz
  fin_cases i
  · change M.Q 0 j = 0 at hz
    have h : M.Q 1 j = 0 := by simpa [hz,hn] using right
    simp [hz,h] at hs
  · change M.Q 1 j = 0 at hz
    have h : M.Q 0 j = 0 := by simpa [hz,hn] using left
    simp [hz,h] at hs

variable [DecidableRel P.graph.Adj]

theorem simple : Function.Injective P.data.energy := by
  rintro ⟨u,i⟩ ⟨v,j⟩ h
  change (P.modesAt u).energy i = (P.modesAt v).energy j at h
  have h1 := P.equation u i
  rw [h] at h1
  have he := quadratic_unique (P.delta u) h1 (P.equation v j)
  have hh : u=v := P.unique (Prod.ext he.1 he.2)
  subst v
  rw [P.distinct u h]

theorem irrational (w : Vertex X) (q : ℚ) : algebraMap ℚ ℝ q ≠ P.data.energy w := by
  intro he
  have h := P.equation w.1 w.2
  change (2*P.data.energy w - ((P.record w.1).1:ℝ))^2 = _ at h
  rw [← he] at h
  apply P.delta w.1
  rw [← Rat.isSquare_intCast_iff]
  refine ⟨2*q-(P.record w.1).1,Rat.cast_injective (α := ℝ) ?_⟩
  simpa [sq] using h.symm

end Board

end A57.TwoLayer
end
