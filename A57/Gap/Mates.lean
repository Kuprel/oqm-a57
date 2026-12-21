import A57.Signs

/-!
# Pairing the noninteger eigenvalues

Expanding a supported sign vector in the orthonormal eigenbasis shows that
the other root of its quadratic is present. No splitting-field assumption
or explicit formula for a root is necessary.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Signs
open Matrix Finset SpectralMixing A57.Order
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : Modes (G.adjMatrix ℝ)}

theorem parseval (D : Modes (G.adjMatrix ℝ)) (x y : V → ℝ) :
    x ⬝ᵥ y = ∑ k, (x ⬝ᵥ D.Q.col k) * (y ⬝ᵥ D.Q.col k) := by
  change _ = (x ᵥ* D.Q) ⬝ᵥ (y ᵥ* D.Q)
  rw [← dotProduct_mulVec,← mulVec_transpose,mulVec_mulVec,D.rows,one_mulVec]

namespace Sides
variable (S : Sides D) {i j f : V}

theorem conjugate_ne (hi : ¬ whole (D.energy i)) : S.partner i ≠ D.energy i := by
  intro h
  apply S.not_rational hi (((S.block i false false : ℚ) + S.block i true true) / 2)
  unfold partner at h
  push_cast
  linarith

theorem appears (hi : ¬ whole (D.energy i)) : ∃ j, D.energy j = S.partner i := by
  by_contra! hn
  have ex (u : V) : S.part i false u = S.overlap i i false * S.amp i (S.side u) *
      S.sign i u := by
    let x := fun v => if v = u then (1:ℝ) else 0
    have he := parseval D (S.part i false) x
    rw [sum_eq_single i] at he
    · have hx (z : V → ℝ) : x ⬝ᵥ z = z u := by simp [dotProduct,x]
      rw [dotProduct_comm,hx,hx] at he
      change S.part i false u = S.overlap i i false * D.Q u i at he
      rw [he,S.entry u i]
      ring
    · intro j _ hij
      have e := S.off hi (fun h => hij (unique S.split S.rank hi _ h.symm).symm) (hn j) false
      exact mul_eq_zero_of_left e _
    · simp
  have ht := ex (S.rep true)
  have hf := ex (S.rep false)
  have hs (b : Bool) : S.sign i (S.rep b) = 1 := by simp [sign,S.chosen,amp]
  simp only [part,S.chosen,if_true,hs,Int.cast_one,mul_one] at ht hf
  have h0 := (mul_eq_zero.mp ht.symm).resolve_right (S.sees hi true)
  simp [h0] at hf

theorem back (hi : ¬ whole (D.energy i)) (h : D.energy j = S.partner i) :
    S.partner j = D.energy i := by
  have hj : ¬ whole (D.energy j) := h.symm ▸ S.other hi
  let x (a : V) := S.block a false false + S.block a true true
  let y (a : V) := S.block a false false * S.block a true true -
    S.block a false true * S.block a true false
  have eq : ((x i : ℝ) - x j)*D.energy j = (y i : ℝ) - y j := by
    have f := S.factor i (D.energy j)
    rw [← h,sub_self,mul_zero] at f
    unfold x y
    push_cast
    linear_combination S.quadratic j - f
  have he : x i = x j := by
    by_contra hn
    apply S.not_rational hj (((y i:ℚ)-y j)/(x i-x j:ℚ))
    push_cast
    exact (eq_div_iff (sub_ne_zero.mpr (by exact_mod_cast hn))).mpr (by rwa [mul_comm])
  have e := congrArg (fun z : ℤ => (z:ℝ)) he
  unfold x at e
  push_cast at e
  unfold partner at *
  linarith

def mate (i : V) := if h : ¬ whole (D.energy i) then (S.appears h).choose else i

theorem mate_eq (hi : ¬ whole (D.energy i)) : D.energy (S.mate i) = S.partner i := by
  rw [mate,dif_pos hi]
  exact (S.appears hi).choose_spec

theorem mate_other (hi : ¬ whole (D.energy i)) : ¬ whole (D.energy (S.mate i)) := by
  rw [S.mate_eq hi]
  exact S.other hi

theorem mate_ne (hi : ¬ whole (D.energy i)) : S.mate i ≠ i := by
  intro e
  exact S.conjugate_ne hi ((S.mate_eq hi).symm.trans (congrArg _ e))

theorem involution : Function.Involutive S.mate := by
  intro i
  by_cases h : ¬ whole (D.energy i)
  · exact (unique S.split S.rank h _ ((S.mate_eq (S.mate_other h)).trans
      (S.back h (S.mate_eq h))).symm).symm
  · simp [mate,h]

theorem on_pair (hi : ¬ whole (D.energy i)) (b : Bool) (z : V → ℝ) :
    S.part i b ⬝ᵥ z = S.overlap i i b * (z ⬝ᵥ D.Q.col i) +
      S.overlap i (S.mate i) b * (z ⬝ᵥ D.Q.col (S.mate i)) := by
  rw [parseval D]
  have hi' := mem_univ i
  rw [← add_sum_erase _ _ hi',sum_eq_single (S.mate i)]
  · rfl
  · intro j hj he
    have hne := (mem_erase.mp hj).1
    have e := S.off hi (fun h => hne (unique S.split S.rank hi _ h.symm).symm)
      (fun h => he (unique S.split S.rank (S.mate_other hi) _ ((S.mate_eq hi).trans h.symm)).symm) b
    exact mul_eq_zero_of_left e _
  · simp [S.mate_ne hi]

end Sides
end A57.Signs
end
