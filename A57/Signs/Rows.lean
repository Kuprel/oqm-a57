import A57.Signs.Sides

/-!
# A signed row has two integer coefficients

For each eigenvector take signed sums over neighbours of each class.
The two sums depend on the row, but their parities are fixed by the
vertex and the class. At two representatives they give a quadratic.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Signs.Sides
open Matrix Finset SpectralMixing A57.Order
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : Modes (G.adjMatrix ℝ)} (S : Sides D)

def coeff (i u : V) (b : Bool) : ℤ :=
  ∑ v, if G.Adj v u ∧ S.side v = b then S.sign i u * S.sign i v else 0

def block (i : V) (a b : Bool) := S.coeff i (S.rep a) b

theorem parity (i j u : V) (b : Bool) : Even (S.coeff i u b - S.coeff j u b) := by
  rw [coeff,coeff,← sum_sub_distrib]
  refine even_sum _ fun v _ => ?_
  split
  · rcases S.one i u with a|a <;> rcases S.one i v with c|c <;>
      rcases S.one j u with d|d <;> rcases S.one j v with e|e <;>
      norm_num [a,c,d,e,Int.even_iff]
  · simp

theorem apply_part (i u : V) (b : Bool) :
    ∑ v, G.adjMatrix ℝ v u * S.part i b v = S.sign i u * (S.coeff i u b : ℝ) := by
  rw [coeff,Int.cast_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro v _
  by_cases h : G.Adj v u
  · by_cases he : S.side v = b
    · simp only [SimpleGraph.adjMatrix_apply,h,part,he,and_self,if_true,one_mul,Int.cast_mul]
      rw [← mul_assoc,← _root_.sq,S.sq,one_mul]
    · simp [SimpleGraph.adjMatrix_apply,part,he]
  · simp [SimpleGraph.adjMatrix_apply,h]

theorem row (i u : V) :
    D.energy i * S.amp i (S.side u) =
      S.coeff i u false * S.amp i false + S.coeff i u true * S.amp i true := by
  have hn : (S.sign i u : ℝ) ≠ 0 := by rcases S.one i u with h|h <;> simp [h]
  apply mul_left_cancel₀ hn
  calc
    _ = D.energy i * D.Q u i := by rw [S.entry u i]; ring
    _ = ∑ v, G.adjMatrix ℝ v u *
        (S.amp i false * S.part i false v + S.amp i true * S.part i true v) :=
      (eigen D i u).symm.trans (sum_congr rfl fun v _ => by rw [S.decompose i v])
    _ = _ := by
      simp only [mul_add,mul_left_comm (G.adjMatrix ℝ _ _) (S.amp _ _),sum_add_distrib,
        ← Finset.mul_sum,S.apply_part]
      ring

theorem on_rep (i : V) (a : Bool) :
    D.energy i * S.amp i a =
      S.block i a false * S.amp i false + S.block i a true * S.amp i true := by
  simpa only [chosen,block] using S.row i (S.rep a)

theorem quadratic (i : V) :
    (D.energy i - S.block i false false)*(D.energy i - S.block i true true) =
      (S.block i false true : ℝ) * S.block i true false := by
  have h := S.on_rep i false
  have g := S.on_rep i true
  rcases S.nonzero i with hx|hx
  · apply mul_right_cancel₀ hx
    linear_combination (D.energy i - S.block i true true) * h + (S.block i false true : ℝ) * g
  · apply mul_right_cancel₀ hx
    linear_combination (S.block i true false : ℝ) * h + (D.energy i - S.block i false false) * g

theorem internal (i : V) (b : Bool) (h : S.amp i (!b) = 0) :
    D.energy i = S.block i b b ∧ S.block i (!b) b = 0 := by
  have hx := S.nonzero i
  have f := S.on_rep i false
  have g := S.on_rep i true
  cases b <;> simp only [Bool.not_false,Bool.not_true] at h ⊢
  · have hn := hx.resolve_right (not_not.mpr h)
    rw [h,mul_zero,add_zero] at f
    rw [h,mul_zero,mul_zero,add_zero] at g
    exact ⟨mul_right_cancel₀ hn f,Int.cast_eq_zero.mp ((mul_eq_zero.mp g.symm).resolve_right hn)⟩
  · have hn := hx.resolve_left (not_not.mpr h)
    rw [h,mul_zero,zero_add] at g
    rw [h,mul_zero,mul_zero,zero_add] at f
    exact ⟨mul_right_cancel₀ hn g,Int.cast_eq_zero.mp ((mul_eq_zero.mp f.symm).resolve_right hn)⟩

theorem sees {i : V} (h : ¬ whole (D.energy i)) (b : Bool) : S.amp i b ≠ 0 := by
  intro e
  exact h ⟨_,(S.internal i (!b) (by simpa)).1⟩

end A57.Signs.Sides
end
