import A57.Signs.Negative

/-!
# Spectral projection onto the negative modes of an automorphism

Projecting a spectral multiplier amounts to taking half the difference
of the rows paired by the permutation. The trace of the projection
counts half the number of moved vertices.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Signs.Sides.Action
open Matrix Finset SpectralMixing SpectralMixing.Layers A57.Order
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : Modes (G.adjMatrix ℝ)}
  {S : Sides D} {e : symmetries G} (E : S.Action e)

def cut (z : V → ℝ) (i : V) := if i ∈ E.neg then z i else 0

theorem project (z : V → ℝ) (u v : V) :
    form D.Q (E.cut z) u v = (form D.Q z u v - form D.Q z (e.val u) v) / 2 := by
  simp only [Layers.entry,← sum_sub_distrib,Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  simp only [E.at_vertex,cut,E.minus]
  rcases E.signs i with h|h <;> rw [h] <;> norm_num

theorem symmetric (z : V → ℝ) (u v : V) : form D.Q (E.cut z) u v = form D.Q (E.cut z) v u := by
  rw [Layers.entry,Layers.entry]
  exact sum_congr rfl fun _ _ => by ring

theorem fixed_row (z : V → ℝ) {u : V} (hu : e.val u = u) (v : V) :
    form D.Q (E.cut z) u v = 0 := by rw [E.project,hu,sub_self,zero_div]

theorem dimension : (moved e).card = 2 * E.neg.card := by
  have hI : form D.Q 1 = 1 := by
    ext u v
    simpa [Layers.entry] using (D.power_entry 0 u v).symm
  have h := Boundary.trace_form D.cols (E.cut 1)
  have hd (u : V) : form D.Q (E.cut 1) u u = (if e.val u ≠ u then 1 else 0) / (2 : ℝ) := by
    rw [E.project,hI]
    by_cases he : e.val u = u <;> simp [Matrix.one_apply,he]
  have ht : (moved e).card / (2 : ℝ) = E.neg.card := by
    rw [Matrix.trace] at h
    simpa only [diag_apply,hd,← Finset.sum_div,cut,Pi.one_apply,sum_boole,
      Finset.filter_mem_eq_inter,univ_inter,moved] using h
  exact_mod_cast (show ((moved e).card : ℝ) = 2 * E.neg.card by linarith)

theorem norm (z : V → ℝ) : ∑ i ∈ E.neg, z i ^ 2 =
    ∑ u ∈ moved e, ∑ v ∈ moved e, form D.Q (E.cut z) u v ^ 2 := by
  calc
    _ = E.cut z ⬝ᵥ E.cut z := by simp [dotProduct,cut,ite_mul,_root_.sq]
    _ = _ := by
      rw [metric_eq D.cols]
      have he (u : V) : ∑ v, form D.Q (E.cut z) u v ^ 2 =
          ∑ v ∈ moved e, form D.Q (E.cut z) u v ^ 2 := by
        symm
        apply sum_subset (subset_univ _)
        intro v _ hv
        rw [E.symmetric,E.fixed_row z (not_ne_iff.mp (mt (moves_iff v).mpr hv))]
        norm_num
      simp only [he]
      symm
      apply sum_subset (subset_univ _)
      intro u _ hu
      refine sum_eq_zero fun v _ => ?_
      rw [E.fixed_row z (not_ne_iff.mp (mt (moves_iff u).mpr hu))]
      norm_num

end A57.Signs.Sides.Action
end
