import A57.Signs.Parity

/-!
# There are at least four noninteger modes off the positive column

The contradiction with the energy bound already starts at order eleven.
Nothing here assumes simplicity of the adjacency spectrum.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Signs
open Matrix Finset SpectralMixing A57.Order
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : Modes (G.adjMatrix ℝ)}

theorem gap {n k : ℝ} (hn : 11 ≤ n) (hk : n ≤ k+4) :
    3 * (n * (n-1)) < k*(k^2-1) := by
  have h : 7 ≤ k := by linarith
  have he : n * (n-1) ≤ (k+4) * (k+3) :=
    mul_le_mul hk (by linarith) (by linarith) (by linarith)
  nlinarith [pow_nonneg (sub_nonneg.mpr h) 3,sq_nonneg (k-7)]

def irrational (D : Modes (G.adjMatrix ℝ)) (i : V) :=
  (univ.erase i).filter fun j => ¬ whole (D.energy j)

theorem Sides.many (S : Sides D) (hn : 11 ≤ Fintype.card V) {i : V}
    (h : Positive D i) : 4 ≤ (irrational D i).card := by
  let s := (univ.erase i).filter fun j => whole (D.energy j)
  obtain ⟨P,hinj⟩ := S.colors
  have he := two_lists s D.energy P (fun j hj => (mem_filter.mp hj).2)
    (fun u hu v hv => hinj u v (mem_filter.mp hu).2 (mem_filter.mp hv).2)
  have hb : (∑ j ∈ s, cost (D.energy j)) ≤ (Fintype.card V : ℝ) * (Fintype.card V - 1 : ℝ) :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans
      (budget D h)
  have hc : s.card + (irrational D i).card = Fintype.card V - 1 := by
    rw [← card_univ,← card_erase_of_mem (mem_univ i)]
    exact card_filter_add_card_filter_not _
  by_contra! hh
  have hk : Fintype.card V ≤ s.card+4 := by omega
  have ht := gap (n := (Fintype.card V : ℝ)) (k := (s.card : ℝ))
    (by exact_mod_cast hn) (by exact_mod_cast hk)
  linarith

end A57.Signs
end
