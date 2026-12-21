import A57.Parity.Model
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# An absolute lower bound for the average rank
-/
set_option autoImplicit false
noncomputable section
namespace A57.Parity
open Finset Matrix
open scoped Classical

open SpectralMixing Polynomial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {K L E : Type*} [Field K] [Field L] [Field E]

theorem compare_roots (M : Model G K) (f : K →+* L) (g : E →+* L) :
    (G.adjMatrix E).charpoly.roots.toFinset.card ≤ (timeAverage G).rank := by
  have h : ((G.adjMatrix E).charpoly.roots.toFinset.image g) ⊆ (univ.image M.z).image f := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have he := (mem_roots (charpoly_monic (G.adjMatrix E)).ne_zero).mp
      (Multiset.mem_toFinset.mp hx)
    have hr : ((G.adjMatrix E).charpoly.map g).IsRoot (g x) := he.map
    rw [← charpoly_map,adj_map,← adj_map G f,charpoly_map,M.factors,IsRoot.def] at hr
    simp only [Polynomial.map_prod,Polynomial.map_sub,map_X,map_C,eval_prod,eval_sub,
      eval_X,eval_C] at hr
    obtain ⟨i,_,hi⟩ := prod_eq_zero_iff.mp hr
    exact mem_image.mpr ⟨M.z i,mem_image_of_mem _ (mem_univ _),(sub_eq_zero.mp hi).symm⟩
  have ht := (card_le_card h).trans (card_image_le.trans M.root_bound)
  rwa [card_image_of_injective _ g.injective] at ht

abbrev Closure := AlgebraicClosure (ZMod 2)

theorem absolute (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.adjMatrix Closure).charpoly.roots.toFinset.card ≤ (timeAverage G).rank := by
  obtain ⟨K,hK,hp,⟨M⟩⟩ := model G
  let _ : Algebra (ZMod 2) (AlgebraicClosure K) :=
    ((algebraMap K (AlgebraicClosure K)).comp (ZMod.castHom (dvd_refl 2) K)).toAlgebra
  let g : Closure →ₐ[ZMod 2] AlgebraicClosure K := IsAlgClosed.lift
  exact compare_roots M (algebraMap K (AlgebraicClosure K)) g.toRingHom

end A57.Parity
end
