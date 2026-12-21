import A57.Lift.Line

/-!
# The eigenvalues agree modulo the principal ideal
-/
set_option autoImplicit false
noncomputable section
namespace A57.Lift
open Finset Matrix
open scoped Classical

open SpectralMixing IsLocalRing A57.Parity
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {R : ValuationSubring ℝ} {D : Modes (G.adjMatrix ℝ)}

variable [CharP (ResidueField R) 2] (T : Chart R D) {i j k l : V}

omit [CharP (ResidueField R) 2] in
theorem action (i u : V) :
    ∑ v, G.adjMatrix R v u * T.q v i = T.value i * T.q u i := by
  apply R.subtype_injective
  rw [T.equation,map_mul,T.value_spec]

omit [CharP (ResidueField R) 2] in
theorem close (h : Linked (T.q.col i) (T.q.col j)) :
    (2:R) ∣ T.value i-T.value j := by
  obtain ⟨r,_,hr⟩ := h
  obtain ⟨u,hu⟩ := T.unit i
  have he : (2:R) ∣ T.value i*T.q u i-r*(T.value j*T.q u j) := by
    rw [← action,← action,mul_sum,← sum_sub_distrib]
    refine Finset.dvd_sum fun v _ => ?_
    rw [mul_left_comm r,← mul_sub]
    exact dvd_mul_of_dvd_right (hr v) _
  have hd := dvd_mul_of_dvd_right (hr u) (T.value j)
  have hh := dvd_sub he hd
  simp only [col_apply,hu] at hh
  convert hh using 1
  ring

omit [CharP (ResidueField R) 2] in
theorem trace_zero : ∑ i, T.value i = 0 := by
  apply R.subtype_injective
  rw [map_sum,map_zero]
  simp only [T.value_spec]
  have ht := Boundary.trace_form D.cols D.energy
  have he : SpectralMixing.Layers.form D.Q D.energy = G.adjMatrix ℝ := D.decomp.symm
  rw [he] at ht
  rw [← ht]
  simp [Matrix.trace,SimpleGraph.adjMatrix_apply]

omit [CharP (ResidueField R) 2] in
theorem leftover (ho : Odd (Fintype.card V)) {e : V}
    (h : ∀ i j, i ≠ e → j ≠ e → (2:R) ∣ T.value i - T.value j) :
    (2:R) ∣ T.value e := by
  obtain ⟨m,hm⟩ := ho
  have hc : (univ.erase e).card = 2*m := by
    rw [card_erase_of_mem (mem_univ _),card_univ,hm]
    omega
  by_cases ht : (univ.erase e).Nonempty
  · obtain ⟨k,hk⟩ := ht
    have ha := Finset.dvd_sum (s := univ.erase e) (a := 2)
      (f := fun j => T.value j-T.value k)
      (fun j hj => h j k (mem_erase.mp hj).1 (mem_erase.mp hk).1)
    rw [sum_sub_distrib,sum_const,hc,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,
      sum_erase_eq_sub (mem_univ _),trace_zero,zero_sub] at ha
    have hh := dvd_add ha (show (2:R) ∣ 2 * (m:R) * T.value k from
      dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    rw [sub_add_cancel] at hh
    exact dvd_neg.mp hh
  have hg := sum_erase_add (s := univ) T.value (mem_univ e)
  rw [not_nonempty_iff_eq_empty.mp ht,sum_empty,zero_add,trace_zero] at hg
  rw [hg]
  exact dvd_zero _

end A57.Lift
end
