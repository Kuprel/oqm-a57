import A57.Signs.Costs

/-!
# A bound for the shifted squares off the positive mode

Taking the ratio of the positive entries along each edge in both
directions bounds the mean degree. The remaining estimate uses the
trace and squared Frobenius norm of the adjacency.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Signs
open Matrix Finset SpectralMixing SpectralMixing.Layers A57.Order
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (D : Modes (G.adjMatrix ℝ))

abbrev Positive (i : V) := ∀ u v, 0 < D.Q u i * D.Q v i

theorem eigen (i u : V) : ∑ v, G.adjMatrix ℝ v u * D.Q v i = D.energy i * D.Q u i := by
  simpa only [pow_one,mul_comm] using D.power_left u i 1

theorem sum_squares :
    ∑ i, cost (D.energy i) = 4 * ∑ u, ∑ v, G.adjMatrix ℝ v u + Fintype.card V := by
  have ht := Boundary.trace_form D.cols D.energy
  have he : form D.Q D.energy = G.adjMatrix ℝ := D.decomp.symm
  rw [he] at ht
  have h0 : ∑ i, D.energy i = 0 := by
    rw [← ht]
    simp [Matrix.trace,SimpleGraph.adjMatrix_apply]
  have hq : ∑ i, D.energy i ^ 2 = ∑ u, ∑ v, G.adjMatrix ℝ v u := by
    rw [show ∑ i, D.energy i ^ 2 = D.energy ⬝ᵥ D.energy from
      sum_congr rfl fun i _ => sq _,metric_eq D.cols,he,sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      by_cases h : G.Adj j i <;> simp [SimpleGraph.adjMatrix_apply,h]
  have hc (i : V) : cost (D.energy i) = 4 * D.energy i ^ 2 + 4 * D.energy i + 1 := by
    unfold cost
    ring
  simp only [hc,sum_add_distrib,← Finset.mul_sum,hq,h0,sum_const,card_univ,nsmul_eq_mul]
  ring

theorem average {i : V} (hp : Positive D i) :
    (∑ u, ∑ v, G.adjMatrix ℝ v u) ≤ Fintype.card V * D.energy i := by
  let f := fun u v => G.adjMatrix ℝ v u * (D.Q v i / D.Q u i)
  have h (u : V) : ∑ v, f u v = D.energy i := by
    have hn := (mul_ne_zero_iff.mp (hp u u).ne').1
    simp only [f,← mul_div_assoc,← Finset.sum_div,eigen,mul_div_cancel_right₀ _ hn]
  have hs : ∑ u, ∑ v, f u v = Fintype.card V * D.energy i := by
    simp only [h,sum_const,card_univ,nsmul_eq_mul]
  have hb (u v : V) : 2 * G.adjMatrix ℝ v u ≤ f u v + f v u := by
    by_cases e : G.Adj v u
    · simp only [f,SimpleGraph.adjMatrix_apply,e,e.symm,if_true,mul_one,one_mul]
      obtain ⟨hv,hu⟩ := mul_ne_zero_iff.mp (hp v u).ne'
      rw [div_add_div _ _ hu hv,le_div_iff₀ (hp u v)]
      nlinarith [sq_nonneg (D.Q u i - D.Q v i)]
    · simp [f,SimpleGraph.adjMatrix_apply,e,show ¬ G.Adj u v from fun a => e a.symm]
  have he := sum_le_sum (s := univ) fun u _ => sum_le_sum (s := univ) fun v _ => hb u v
  simp only [← Finset.mul_sum,sum_add_distrib,hs] at he
  have hs' : ∑ v, ∑ u, f u v = Fintype.card V * D.energy i := sum_comm.trans hs
  rw [hs'] at he
  linarith

theorem budget {i : V} (hp : Positive D i) :
    (∑ j ∈ univ.erase i, cost (D.energy j)) ≤ (Fintype.card V : ℝ) * (Fintype.card V - 1 : ℝ) := by
  rw [sum_erase_eq_sub (mem_univ _),sum_squares,cost]
  nlinarith [average D hp,sq_nonneg (2*D.energy i+1-Fintype.card V)]

end A57.Signs
end
