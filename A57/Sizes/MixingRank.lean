import A57.Sizes.Directions

/-!
# The difference of the two ranks is the physical average rank
-/
set_option autoImplicit false
noncomputable section
namespace A57.Sizes
open Finset Matrix
open scoped Classical

open A57.Hankel SpectralMixing Submodule
variable {V : Type*} [Fintype V] [DecidableEq V]
  {A : Matrix V V ℝ} (D : Modes A)

def compress : (V × V → ℝ) →ₗ[ℝ] (V × V → ℝ) where
  toFun f p := if D.energy p.1 = D.energy p.2 then
    push D.Qᵀ ((line V).symm f) p.1 p.2 else 0
  map_add' f g := by
    ext p
    simp only [map_add,Matrix.add_apply,Pi.add_apply]
    split <;> simp
  map_smul' r f := by
    ext p
    simp only [map_smul,Matrix.smul_apply,Pi.smul_apply,RingHom.id_apply]
    split <;> simp

theorem compress_ker :
    LinearMap.ker (compress D) = span ℝ (Set.range (cross A).col) := by
  rw [directions]
  ext f
  have h : Vanishes A ((line V).symm f) ↔
      ∀ i j, D.energy i = D.energy j → push D.Qᵀ ((line V).symm f) i j = 0 := by
    simpa only [Matrix.mul_one] using
      spectral_iff (X := 1) (F := 1) D (by simp) (by simp) ((line V).symm f)
  rw [LinearMap.mem_ker,LinearMap.mem_range]
  change _ ↔ ∃ Y, line V (delta A Y) = f
  simp_rw [← LinearEquiv.eq_symm_apply]
  change _ ↔ Vanishes A ((line V).symm f)
  rw [h]
  constructor
  · intro he i j e
    simpa [compress,e] using congrFun he (i,j)
  · intro he
    funext ⟨i,j⟩
    by_cases e : D.energy i = D.energy j
    · simp [compress,e,he i j e]
    · simp [compress,e]

theorem compress_diag :
    compress D ∘ (marks V ℝ).col = D.feature.row := by
  funext u p
  have he : (line V).symm ((marks V ℝ).col u) =
      vecMulVec (Pi.single u 1) (Pi.single u 1) := by
    ext i j
    change (if u = i ∧ u = j then (1 : ℝ) else 0) =
      (Pi.single u 1 : V → ℝ) i * (Pi.single u 1 : V → ℝ) j
    by_cases hi : i = u <;> by_cases hj : j = u <;>
      simp [hi,hj,eq_comm (a := u)]
  have hh := push_outer D.Qᵀ (Pi.single u 1)
  rw [mulVec_single_one,col_transpose] at hh
  simp only [Function.comp_apply,compress,LinearMap.coe_mk,AddHom.coe_mk,he,hh]
  rfl

theorem rank_gain : (wide A).rank = (cross A).rank + D.mixing.rank := by
  rw [wide,gain _ _ (compress D) (compress_ker D),compress_diag,D.mixing_rank,
    Matrix.rank_eq_finrank_span_row D.feature]

theorem physical_gain (G : SimpleGraph V) [DecidableRel G.Adj] :
    (wide (G.adjMatrix ℝ)).rank = (cross (G.adjMatrix ℝ)).rank + (timeAverage G).rank := by
  rw [timeAverage_eq]
  exact rank_gain (modes (adjacency_hermitian G))

end A57.Sizes
end
