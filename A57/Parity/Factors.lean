import A57.Parity.Chart

/-!
# Factorization and trace over the residue field
-/
set_option autoImplicit false
noncomputable section
namespace A57.Parity
open Finset Matrix
open scoped Classical

open SpectralMixing IsLocalRing Polynomial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {R : ValuationSubring ℝ} {D : Modes (G.adjMatrix ℝ)}
namespace Chart
variable (T : Chart R D)

theorem factors : (G.adjMatrix (ResidueField R)).charpoly =
    ∏ i, (X - C (T.root i)) := by
  have hr : (G.adjMatrix ℝ).charpoly = ∏ i, (X - C (D.energy i)) := by
    conv_lhs => rw [D.decomp]
    rw [charpoly_mul_comm,← mul_assoc,D.cols,one_mul,charpoly_diagonal]
  have h : (G.adjMatrix R).charpoly = ∏ i, (X - C (T.value i)) := by
    apply Polynomial.map_injective _ R.subtype_injective
    rw [← charpoly_map,adj_map,hr]
    simp only [Polynomial.map_prod,Polynomial.map_sub,map_X,map_C,T.value_spec]
  rw [← adj_map G (residue R),charpoly_map,h]
  simp only [Polynomial.map_prod,Polynomial.map_sub,map_X,map_C,root]

theorem zero_trace : ∑ i, T.root i = 0 := by
  have hr : ∑ i, D.energy i = 0 := by
    rw [← trace_diagonal,← one_mul (diagonal D.energy),← D.cols,mul_assoc,
      trace_mul_comm,← D.decomp]
    simp [Matrix.trace,SimpleGraph.adjMatrix_apply]
  have h : ∑ i, T.value i = 0 := by
    apply R.subtype_injective
    rw [map_sum,map_zero]
    simpa only [T.value_spec] using hr
  rw [show (∑ i, T.root i) = residue R (∑ i, T.value i) by rw [map_sum],h,map_zero]

theorem square_occurs [CharP (ResidueField R) 2] (i : V) :
    ∃ j, T.root j = T.root i ^ 2 := by
  have he := congrArg (Polynomial.map (frobenius (ResidueField R) 2)) T.factors
  rw [← charpoly_map,adj_map,T.factors] at he
  have h := congrArg (Polynomial.eval (T.root i ^ 2)) he
  simp only [Polynomial.map_prod,Polynomial.map_sub,map_X,map_C,frobenius_def,eval_prod,
    eval_sub,eval_X,eval_C] at h
  rw [prod_eq_zero (f := fun j => T.root i ^ 2 - T.root j ^ 2) (mem_univ i) (sub_self _)] at h
  obtain ⟨j,_,hj⟩ := prod_eq_zero_iff.mp h
  exact ⟨j,(sub_eq_zero.mp hj).symm⟩

end Chart

end A57.Parity
end
