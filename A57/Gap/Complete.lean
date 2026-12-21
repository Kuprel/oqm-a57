import A57.Gap.Lower

/-!
# A complete graph cannot be the four-vertex output

Off the positive column all energies of a complete graph are -1.
Three such columns are incompatible with the split at rank two.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Signs
open Matrix Finset SpectralMixing A57.Order
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : Modes (G.adjMatrix ℝ)}

theorem full_energy (h : ∀ x y : V, x ≠ y → G.Adj x y) (D : Modes (G.adjMatrix ℝ))
    (i u : V) :
    (D.energy i + 1)*D.Q u i = ∑ v, D.Q v i := by
  have he (v : V) : G.adjMatrix ℝ v u * D.Q v i =
      D.Q v i - (if v = u then D.Q v i else 0) := by
    by_cases hv : v = u
    · simp [hv,SimpleGraph.adjMatrix_apply]
    · simp [SimpleGraph.adjMatrix_apply,h _ _ hv,hv]
  rw [add_mul,one_mul,← eigen]
  simp only [he,sum_sub_distrib,sum_ite_eq',mem_univ,if_true,sub_add_cancel]

theorem full_off (h : ∀ x y : V, x ≠ y → G.Adj x y)
    {i f : V} (hp : Positive D f) (hne : i ≠ f) : D.energy i = -1 := by
  by_contra e
  have hn : D.energy i + 1 ≠ 0 := by intro k; apply e; linarith
  obtain ⟨u,hu⟩ := D.column_nonzero i
  have ht (v : V) : D.Q v i = D.Q u i :=
    mul_left_cancel₀ hn ((full_energy h D _ v).trans (full_energy h D _ u).symm)
  have ho := congrFun (congrFun D.cols i) f
  rw [mul_apply,one_apply,if_neg hne] at ho
  have hz : ∑ v, D.Q v f = 0 := by
    apply mul_left_cancel₀ hu
    rw [mul_zero,← ho,Finset.mul_sum]
    exact sum_congr rfl fun v _ => by rw [transpose_apply,ht v]
  have pos : 0 < ∑ v, D.Q u f * D.Q v f :=
    sum_pos (fun v _ => hp u v) ⟨u,mem_univ u⟩
  rw [← Finset.mul_sum,hz,mul_zero] at pos
  exact lt_irrefl _ pos

namespace Sides
variable (S : Sides D) {i j f : V}

include S in
theorem not_full (hn : Fintype.card V = 4) (hp : Positive D f)
    (h : ∀ x y : V, x ≠ y → G.Adj x y) : False := by
  have e := S.fiber_size (univ.erase f) 1 (by
    intro i hi
    rw [full_off h hp (mem_erase.mp hi).1]
    exact ⟨⟨-1,by norm_num⟩,by norm_num [cost]⟩)
  rw [card_erase_of_mem (mem_univ _),card_univ,hn] at e
  omega

end Sides
end A57.Signs
end
