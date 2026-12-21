import A57.Signs.Planes

/-!
# Orthogonality to both parts of a noninteger mode

Only an eigenvalue and its possible quadratic partner can see the
corresponding plane. This gives separate orthogonality on each class.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Signs
open Matrix Finset SpectralMixing A57.Order
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : Modes (G.adjMatrix ℝ)}

theorem unique {i : V} (hs : D.Split) (hr : D.mixing.rank = 2)
    (hi : ¬ whole (D.energy i)) (j : V) (h : D.energy i = D.energy j) : i = j := by
  let _ : Nonempty V := ⟨i⟩
  by_contra hn
  exact hi (hs.integer_energy hr hn h)

theorem multiply (D : Modes (G.adjMatrix ℝ)) (x : V → ℝ) (j : V) :
    (∑ u, (∑ v, G.adjMatrix ℝ v u * x v) * D.Q u j) =
       D.energy j * (x ⬝ᵥ D.Q.col j) := by
  simp only [Finset.sum_mul]
  rw [sum_comm,dotProduct,Finset.mul_sum]
  refine sum_congr rfl fun v _ => ?_
  have h := congrArg (x v * ·) (eigen D j v)
  rw [Finset.mul_sum] at h
  rw [show D.energy j * (x v * D.Q.col j v) = x v * (D.energy j * D.Q v j) by
    change _ * (_ * D.Q v j) = _; ring,← h]
  refine sum_congr rfl fun u _ => ?_
  have he : G.adjMatrix ℝ v u = G.adjMatrix ℝ u v := by
    by_cases e : G.Adj v u
    · simp [SimpleGraph.adjMatrix_apply,e,e.symm]
    · simp [SimpleGraph.adjMatrix_apply,e,show ¬ G.Adj u v from fun h => e h.symm]
  rw [he]
  ring

namespace Sides
variable (S : Sides D) {i j : V}

def partner (i : V) : ℝ := S.block i false false + (S.block i true true : ℝ) - D.energy i

theorem other (h : ¬ whole (D.energy i)) : ¬ whole (S.partner i) := by
  rintro ⟨z,hz⟩
  apply h
  refine ⟨S.block i false false + S.block i true true - z,?_⟩
  unfold partner at hz
  push_cast
  linarith

theorem factor (i : V) (r : ℝ) :
    (r - S.block i false false)*(r - S.block i true true) -
      (S.block i false true : ℝ) * S.block i true false =
    (r - D.energy i)*(r - S.partner i) := by
  unfold partner
  linear_combination S.quadratic i

def overlap (i j : V) (b : Bool) := S.part i b ⬝ᵥ D.Q.col j

theorem dot_block (hi : ¬ whole (D.energy i)) (j : V) (b : Bool) :
    D.energy j * S.overlap i j b =
      S.block i false b * S.overlap i j false + S.block i true b * S.overlap i j true := by
  unfold overlap
  rw [← multiply]
  simp only [S.plane hi,add_mul,sum_add_distrib,mul_assoc,dotProduct,← Finset.mul_sum]
  rfl

theorem off (hi : ¬ whole (D.energy i)) (hne : D.energy j ≠ D.energy i)
    (hn : D.energy j ≠ S.partner i) (b : Bool) : S.overlap i j b = 0 := by
  have hnz := mul_ne_zero (sub_ne_zero.mpr hne) (sub_ne_zero.mpr hn)
  have h := S.dot_block hi j false
  have g := S.dot_block hi j true
  apply mul_left_cancel₀ hnz
  rw [mul_zero,← S.factor]
  cases b
  · linear_combination (D.energy j - S.block i true true) * h + (S.block i true false : ℝ) * g
  · linear_combination (S.block i false true : ℝ) * h + (D.energy j - S.block i false false) * g

theorem orthogonal (hi : ¬ whole (D.energy i)) (hne : D.energy j ≠ D.energy i)
    (hn : D.energy j ≠ S.partner i) (b : Bool) (hj : S.amp j b ≠ 0) :
    S.part i b ⬝ᵥ S.part j b = 0 := by
  apply mul_right_cancel₀ hj
  rw [zero_mul,← S.off hi hne hn b]
  unfold overlap
  rw [dotProduct,dotProduct,Finset.sum_mul]
  refine sum_congr rfl fun u _ => ?_
  change _ = S.part i b u * D.Q u j
  rw [S.entry u j]
  by_cases h : S.side u = b <;> simp [part,h,mul_assoc]

end Sides
end A57.Signs
end
