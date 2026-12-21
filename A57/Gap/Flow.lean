import A57.Gap.Supports

/-!
# The cross coefficients

Counting a signed sum of cross edges from its two ends gives p B = q D.
The same computation at the positive mode counts all edges.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Signs
open Matrix Finset SpectralMixing A57.Order
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : Modes (G.adjMatrix ℝ)}

namespace Sides
variable (S : Sides D) {i j f : V}

def flux (i : V) (b c : Bool) :=
  ∑ u ∈ S.level b, ∑ v ∈ S.level c, if G.Adj v u then S.sign i u * S.sign i v else (0:ℤ)

theorem count_flux (hi : ¬ whole (D.energy i)) (b c : Bool) :
    S.flux i b c = S.size b * S.block i b c := by
  have h (u : V) (hu : u ∈ S.level b) :
      (∑ v ∈ S.level c, if G.Adj v u then S.sign i u * S.sign i v else (0:ℤ)) =
        S.block i b c := by
    rw [← (S.mem u b).mp hu,← S.constant hi,level,sum_filter,coeff]
    refine sum_congr rfl fun v _ => ?_
    split_ifs <;> simp_all
  rw [flux,sum_congr rfl h,sum_const,nsmul_eq_mul,size]

theorem cross (hi : ¬ whole (D.energy i)) :
    (S.size false : ℤ) * S.block i false true = S.size true * S.block i true false := by
  rw [← S.count_flux hi,← S.count_flux hi,flux,flux,sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  by_cases h : G.Adj u v
  · simp [h,h.symm,mul_comm]
  · simp [h,show ¬ G.Adj v u from fun e => h e.symm]

theorem all_edges (hi : ¬ whole (D.energy i)) (hp : Positive D i) :
    (∑ u, ∑ v, G.adjMatrix ℝ v u) =
    S.size false * (S.block i false false + (S.block i false true : ℝ)) +
    S.size true * (S.block i true false + (S.block i true true : ℝ)) := by
  have h (b c : Bool) :
      (∑ u ∈ S.level b, ∑ v ∈ S.level c, G.adjMatrix ℝ v u) = S.size b * (S.block i b c : ℝ) := by
    simpa [flux,S.positive_sign hp,SimpleGraph.adjMatrix_apply] using
      congrArg (fun v : ℤ => (v:ℝ)) (S.count_flux hi b c)
  rw [← S.across]
  simp only [← S.across (fun v => G.adjMatrix ℝ v _),sum_add_distrib,h,mul_add]

theorem cross_ne (hi : ¬ whole (D.energy i)) :
    S.block i false true ≠ 0 ∧ S.block i true false ≠ 0 := by
  have h (b : Bool) : D.energy i - S.block i b b ≠ 0 :=
    sub_ne_zero.mpr (fun he => hi ⟨_,he⟩)
  have h' := mul_ne_zero (h false) (h true)
  rw [S.quadratic,mul_ne_zero_iff] at h'
  exact_mod_cast h'

theorem cross_pos (hi : ¬ whole (D.energy i)) :
    0 < S.block i false true * S.block i true false := by
  have p : (0 : ℤ) < S.size false := by exact_mod_cast S.size_pos false
  have q : (0 : ℤ) < S.size true := by exact_mod_cast S.size_pos true
  apply pos_of_mul_pos_right _ p.le
  rw [← mul_assoc,S.cross hi,mul_assoc,← _root_.sq]
  exact mul_pos q (sq_pos_of_ne_zero (S.cross_ne hi).2)

theorem pair_cost (hi : ¬ whole (D.energy i)) :
    cost (D.energy i) + cost (D.energy (S.mate i)) =
    cost (S.block i false false) + cost (S.block i true true) +
      8 * S.block i false true * (S.block i true false : ℝ) := by
  rw [S.mate_eq hi,partner]
  unfold cost
  linear_combination 8 * S.quadratic i

end Sides
end A57.Signs
end
