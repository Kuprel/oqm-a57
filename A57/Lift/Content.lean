import A57.Lift.Corner

/-!
# The characteristic polynomial at a common lift
-/
set_option autoImplicit false
noncomputable section
namespace A57.Lift
open Finset Matrix
open scoped Classical

open SpectralMixing IsLocalRing A57.Parity
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {R : ValuationSubring ℝ} {D : Modes (G.adjMatrix ℝ)}

open Polynomial
variable (T : Chart R D)

theorem split : (G.adjMatrix ℤ).charpoly.map (algebraMap ℤ R) =
    ∏ i, (X-C (T.value i)) := by
  have hr : (G.adjMatrix ℝ).charpoly = ∏ i, (X-C (D.energy i)) := by
    conv_lhs => rw [D.decomp]
    rw [charpoly_mul_comm,← mul_assoc,D.cols,one_mul,charpoly_diagonal]
  rw [← charpoly_map,adj_map]
  apply Polynomial.map_injective _ R.subtype_injective
  rw [← charpoly_map,adj_map,hr]
  simp only [Polynomial.map_prod,Polynomial.map_sub,map_X,map_C,T.value_spec]

theorem content {e : V} {z : R} (h : ∀ i, i ≠ e → (2:R) ∣ T.value i-z) :
    (2:R[X])^(Fintype.card V-1) ∣
      ((G.adjMatrix ℤ).charpoly.map (algebraMap ℤ R)).comp (2*X+C z) := by
  let f := fun i => (X-C (T.value i)).comp (2*X+C z)
  rw [split T,Polynomial.prod_comp,← prod_erase_mul univ f (mem_univ e)]
  apply dvd_mul_of_dvd_left
  have he : (∏ _i ∈ univ.erase e, (2:R[X])) = (2:R[X])^(Fintype.card V-1) := by
    rw [Finset.prod_const,card_erase_of_mem (mem_univ _),card_univ]
  rw [← he]
  refine prod_dvd_prod_of_dvd _ _ fun i hi => ?_
  obtain ⟨t,ht⟩ := h i (mem_erase.mp hi).1
  have hh := congrArg (C : R →+* R[X]) ht
  rw [_root_.map_sub,_root_.map_mul,C_ofNat] at hh
  refine ⟨X-C t,?_⟩
  simp only [f,Polynomial.sub_comp,X_comp,C_comp]
  linear_combination -hh

end A57.Lift
end
