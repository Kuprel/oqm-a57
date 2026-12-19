import A57.StateTheorems
import A57.Consequences

/-!
# The rational adjacency characteristic polynomial always factors

An irreducible characteristic polynomial would force n different
average rows. At rank two this forces regularity. But a regular graph
has a rational eigenvalue.
-/

set_option autoImplicit false
noncomputable section
namespace A57.Order
open Matrix Finset SpectralMixing
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

omit [DecidableEq V] in
theorem equal_degrees (hc : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ∃ u v : V, u ≠ v ∧ G.degree u = G.degree v := by
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
  have hp (v : V) := hc.preconnected.degree_pos_of_nontrivial v
  let f : V → Fin (Fintype.card V - 1) := fun v => ⟨G.degree v - 1,by
    have h := G.degree_lt_card_verts v
    omega⟩
  have hi : ¬Function.Injective f := by
    intro h
    have he := Fintype.card_le_of_injective f h
    rw [Fintype.card_fin] at he
    omega
  obtain ⟨u,v,he,hne⟩ := Function.not_injective_iff.mp hi
  have h : G.degree u - 1 = G.degree v - 1 := congrArg Fin.val he
  exact ⟨u,v,hne,by have := hp u; have := hp v; omega⟩

theorem nonregular_bound (hc : G.Connected) (hr : (timeAverage G).rank = 2)
    {a b : V} (hne : G.degree a ≠ G.degree b) :
    (univ.image (timeAverage G).row).card < Fintype.card V := by
  have hn : 2 ≤ Fintype.card V := hr ▸ (timeAverage G).rank_le_card_width
  obtain ⟨u,v,hne',he⟩ := equal_degrees hc hn
  rw [timeAverage_eq] at hr ⊢
  obtain ⟨c,_,h⟩ := A57.degree_formula G hne hr
  have hu : (averageMixing G).row u = (averageMixing G).row v := by
    funext w
    change averageMixing G u w = averageMixing G v w
    rw [h,h]
    simp only [centeredDegree,he]
  rw [← card_univ]
  refine lt_of_le_of_ne card_image_le fun heq => ?_
  exact hne' ((card_image_iff.mp heq) (mem_univ _) (mem_univ _) hu)

theorem rational_charpoly_root {r : ℝ} (he : r ∈ _root_.spectrum ℝ (G.adjMatrix ℝ)) :
    Polynomial.aeval r (G.adjMatrix ℚ).charpoly = 0 := by
  have hm : (G.adjMatrix ℚ).map (algebraMap ℚ ℝ) = G.adjMatrix ℝ := by
    ext u v
    by_cases h : G.Adj u v <;> simp [SimpleGraph.adjMatrix_apply,h]
  rw [mem_spectrum_iff_isRoot_charpoly,← hm,charpoly_map,
    Polynomial.IsRoot.def,Polynomial.eval_map] at he
  exact (Polynomial.aeval_def _ _).trans he

theorem regular_root {k : ℕ} (hc : G.Connected) (h : ∀ u, G.degree u = k) :
    (G.adjMatrix ℚ).charpoly.IsRoot (k:ℚ) := by
  rw [← mem_spectrum_iff_isRoot_charpoly, spectrum.mem_iff,← mulVec_injective_iff_isUnit]
  intro hi
  let w := Function.const V (1:ℚ)
  have hh : (algebraMap ℚ (Matrix V V ℚ) k - G.adjMatrix ℚ) *ᵥ w = 0 := by
    rw [Algebra.algebraMap_eq_smul_one,sub_mulVec,smul_mulVec,one_mulVec]
    ext v
    simp [w,h]
  obtain ⟨u⟩ := hc.nonempty
  have hw : w = 0 := hi (hh.trans (mulVec_zero _).symm)
  exact one_ne_zero (congrFun hw u : (1:ℚ) = 0)

/-- This excludes a rationally irreducible characteristic polynomial
without any assumption on diameter, spectrum, degrees or level counts. -/
theorem reducible (hc : G.Connected) (hr : (timeAverage G).rank = 2) :
    ¬Irreducible (G.adjMatrix ℚ).charpoly := by
  intro hi
  have hn : 2 ≤ Fintype.card V := hr ▸ (timeAverage G).rank_le_card_width
  obtain ⟨u⟩ := hc.nonempty
  by_cases reg : ∀ v, G.degree v = G.degree u
  · have hd := Polynomial.degree_eq_one_of_irreducible_of_root hi (regular_root hc reg)
    have hh : (G.adjMatrix ℚ).charpoly.natDegree = 1 := Polynomial.natDegree_eq_of_degree_eq_some hd
    rw [charpoly_natDegree_eq_dim] at hh
    omega
  push Not at reg
  obtain ⟨v,hv⟩ := reg
  let D := modes (adjacency_hermitian G)
  have root : D.energy u ∈ _root_.spectrum ℝ (G.adjMatrix ℝ) := by
    rw [mem_spectrum_iff_isRoot_charpoly,← Polynomial.mem_roots
      (G.adjMatrix ℝ).charpoly_monic.ne_zero,D.roots_modes]
    exact Multiset.mem_map.mpr ⟨u,mem_univ _,rfl⟩
  have he := minpoly.eq_of_irreducible_of_monic hi (rational_charpoly_root root)
    (G.adjMatrix ℚ).charpoly_monic
  have lt := (eigenvalue_degree hc hr root).2.trans_lt (nonregular_bound hc hr hv)
  rw [← he,charpoly_natDegree_eq_dim] at lt
  exact lt_irrefl _ lt

end A57.Order
end
