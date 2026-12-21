import A57.Parity.Place
import A57.Signs.Energy

/-!
# Scaling every eigendirection before reduction
-/
set_option autoImplicit false
noncomputable section
namespace A57.Parity
open Finset Matrix
open scoped Classical

open SpectralMixing IsLocalRing
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {R : ValuationSubring ℝ} {D : Modes (G.adjMatrix ℝ)}

structure Chart (R : ValuationSubring ℝ) (D : Modes (G.adjMatrix ℝ)) where
  a : V → ℝ
  q : Matrix V V R
  nz : ∀ i, a i ≠ 0
  unit : ∀ i, ∃ u, q u i = 1
  spec : ∀ i u, R.subtype (q u i) * a i = D.Q u i

theorem charts (R : ValuationSubring ℝ) (D : Modes (G.adjMatrix ℝ)) :
    Nonempty (Chart R D) := by
  have hn (i : V) : D.Q.col i ≠ 0 := by
    intro h
    have he := congrArg (fun M : Matrix V V ℝ => M i i) D.cols
    have hz (u : V) : D.Q u i = 0 := congrFun h u
    simp [Matrix.mul_apply,hz] at he
  choose a q ha hq he using fun i => normalize R (D.Q.col i) (hn i)
  exact ⟨a,Matrix.of fun u i => q i u,ha,hq,he⟩

omit [Fintype V] [DecidableEq V] in
theorem adj_map {K L : Type*} [CommRing K] [CommRing L] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : K →+* L) : (G.adjMatrix K).map f = G.adjMatrix L := by
  ext u v
  by_cases h : G.Adj u v <;> simp [SimpleGraph.adjMatrix_apply,h]

namespace Chart
variable (T : Chart R D)

def value (i : V) : R := ∑ v, G.adjMatrix R v (T.unit i).choose * T.q v i

theorem equation (i u : V) :
    R.subtype (∑ v, G.adjMatrix R v u * T.q v i) = D.energy i * R.subtype (T.q u i) := by
  have he (v : V) : R.subtype (G.adjMatrix R v u) = G.adjMatrix ℝ v u :=
    congrArg (fun M => M v u) (adj_map G R.subtype)
  apply mul_right_cancel₀ (T.nz i)
  simp only [map_sum,map_mul,he,Finset.sum_mul,mul_assoc,T.spec,Signs.eigen]

theorem value_spec (i : V) : R.subtype (T.value i) = D.energy i := by
  rw [value,T.equation,(T.unit i).choose_spec,map_one,mul_one]

abbrev vector := T.q.map (residue R)
abbrev root (i : V) := residue R (T.value i)

theorem vector_ne (i : V) : T.vector.col i ≠ 0 := by
  obtain ⟨u,h⟩ := T.unit i
  intro he
  have hz : residue R (T.q u i) = 0 := congrFun he u
  rw [h,map_one] at hz
  exact one_ne_zero hz

theorem eigen (i : V) :
    (G.adjMatrix (ResidueField R)).mulVec (T.vector.col i) = T.root i • T.vector.col i := by
  funext u
  have he : ∑ v, G.adjMatrix R v u * T.q v i = T.value i * T.q u i := by
    apply R.subtype_injective
    rw [T.equation,map_mul,T.value_spec]
  have hs (v : V) : residue R (G.adjMatrix R v u) = G.adjMatrix (ResidueField R) u v := by
    by_cases h : G.Adj v u
    · simp [SimpleGraph.adjMatrix_apply,h,h.symm]
    · simp [SimpleGraph.adjMatrix_apply,h,mt SimpleGraph.Adj.symm h]
  simpa only [map_sum,map_mul,hs,mulVec,dotProduct,Pi.smul_apply,smul_eq_mul,
    vector,root,col_apply,Matrix.map_apply] using congrArg (residue R) he

theorem perp {i j : V} (h : i ≠ j) :
    T.vector.col i ⬝ᵥ T.vector.col j = 0 := by
  have he : ∑ u, T.q u i * T.q u j = 0 := by
    apply R.subtype_injective
    apply mul_right_cancel₀ (mul_ne_zero (T.nz i) (T.nz j))
    rw [map_zero,zero_mul,map_sum,Finset.sum_mul]
    have ht := congrArg (fun M : Matrix V V ℝ => M i j) D.cols
    simp only [Matrix.mul_apply,transpose_apply,Matrix.one_apply,if_neg h] at ht
    refine Eq.trans ?_ ht
    exact sum_congr rfl fun u _ => by rw [map_mul,mul_mul_mul_comm,T.spec,T.spec]
  simpa only [map_sum,map_mul,map_zero,dotProduct,vector,col_apply,Matrix.map_apply] using congrArg (residue R) he

end Chart

end A57.Parity
end
