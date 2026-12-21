import A57.Parity.Odd

/-!
# When squaring swaps the two roots
-/
set_option autoImplicit false
noncomputable section
namespace A57.Parity
open Finset Matrix
open scoped Classical

open SpectralMixing Module Submodule Polynomial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {K : Type*} [Field K]
namespace Model
variable (M : Model G K)

variable [CharP K 2]
variable (hr : (timeAverage G).rank ≤ 2) {i j : V} (hij : M.z i ≠ M.z j)

omit [CharP K 2] in
theorem swapped_count {x y : K} (h : x ≠ y) {a b : ℕ}
    (he : (X - C x)^a * (X - C y)^b = (X - C y)^a * (X - C x)^b) : a = b := by
  have hr := congrArg (fun P => Multiset.count x (Polynomial.roots P)) he
  have hx := X_sub_C_ne_zero x
  have hy := X_sub_C_ne_zero y
  rw [roots_mul (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy)),
    roots_mul (mul_ne_zero (pow_ne_zero _ hy) (pow_ne_zero _ hx))] at hr
  simpa only [roots_pow,roots_X_sub_C,Multiset.count_add,Multiset.count_nsmul,
    Multiset.count_singleton,ite_true,if_neg h,mul_zero,mul_one,add_zero,zero_add] using hr

include hr hij

theorem conjugate (hi : M.z i ^ 2 ≠ M.z i) :
    M.z i ^ 2 = M.z j ∧ M.z j ^ 2 = M.z i ∧ M.z i + M.z j = 1 ∧ M.z i * M.z j = 1 := by
  have hx : M.z i ^ 2 = M.z j := by
    obtain ⟨k,hk⟩ := M.square i
    exact hk.symm.trans ((M.only hr hij k).resolve_left fun h => hi (hk.symm.trans h))
  have hy : M.z j ^ 2 = M.z i := by
    obtain ⟨k,hk⟩ := M.square j
    refine hk.symm.trans ((M.only hr hij k).resolve_right ?_)
    intro h
    apply hij
    apply (frobenius K 2).injective
    exact hx.trans (h.symm.trans hk)
  have hs : (M.z i + M.z j) ^ 2 = M.z i + M.z j := by
    rw [← frobenius_def,map_add,frobenius_def,frobenius_def,hx,hy,add_comm]
  have hp : (M.z i * M.z j) ^ 2 = M.z i * M.z j := by rw [mul_pow,hx,hy,mul_comm]
  refine ⟨hx,hy,(binary hs).resolve_left ?_,(binary hp).resolve_left ?_⟩
  · rw [← CharTwo.sub_eq_add]
    exact sub_ne_zero.mpr hij
  · intro hz
    rcases mul_eq_zero.mp hz with hz|hz
    · exact hi (by rw [hz]; norm_num)
    rw [hz] at hx
    exact hij (by rw [hz]; exact eq_zero_of_pow_eq_zero hx)

theorem degree_two (hi : M.z i ^ 2 ≠ M.z i) :
    ∃ m : ℕ, Fintype.card V = 4*m ∧
      (G.adjMatrix K).charpoly = (X^2 + X + 1) ^ (2*m) := by
  obtain ⟨hx,hy,hs,hp⟩ := M.conjugate hr hij hi
  obtain ⟨a,b,_,_,hn,ht,_,hf⟩ := M.multiplicities hr hij
  have he := congrArg (Polynomial.map (frobenius K 2)) hf
  rw [← charpoly_map,adj_map,hf] at he
  simp only [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,map_X,map_C,
    frobenius_def,hx,hy] at he
  have ha := swapped_count hij he
  subst b
  rw [← mul_add,hs,mul_one,CharP.cast_eq_zero_iff K 2] at ht
  obtain ⟨m,hm⟩ := ht
  refine ⟨m,by omega,?_⟩
  rw [hf,← mul_pow,hm]
  congr 1
  have hs' : C (M.z i) + C (M.z j) = (1 : K[X]) := by rw [← map_add,hs,map_one]
  have hp' : C (M.z i) * C (M.z j) = (1 : K[X]) := by rw [← map_mul,hp,map_one]
  rw [CharTwo.sub_eq_add,CharTwo.sub_eq_add]
  linear_combination X * hs' + hp'

end Model

end A57.Parity
end
