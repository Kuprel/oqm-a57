import Witness.Change

/-!
# The Hadamard multiplication rule

The hypotheses separate the work on the original quartics, the choice of
displacements, and the short signed binary code for the new shifts.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Finset Matrix SpectralMixing Filter Topology

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {H : Hadamard I}

/-- The separation properties of (H2). After common scaling the constant
column is even. Before applying the individual signs, all other shifts
are distinct and congruent to one common odd residue modulo four. -/
structure Encoded (P : Displacements n H) (p : ℤ) where
  factor : ℤ
  nonzero : factor ≠ 0
  multiple : p ∣ factor
  even : ∀ u, ∃ x : ℤ, P.offset u H.unit = factor * (2*x)
  expand : ∀ u, ∃ A : I → ℤ, (∀ i j, (A i + A j) % 4 = 2) ∧ Function.Injective A ∧
    ∀ j, j ≠ H.unit → ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ P.offset u j = factor * (σ * A j)

namespace Encoded
variable {P : Displacements n H} {p : ℤ} (E : Encoded P p)

include E in
theorem divides (u : Word n) (j : I) : p ∣ P.offset u j := by
  apply dvd_trans E.multiple
  by_cases hj : j = H.unit
  · obtain ⟨x,hx⟩ := E.even u
    exact ⟨2*x,hj ▸ hx⟩
  obtain ⟨_,_,_,h⟩ := E.expand u
  obtain ⟨σ,_,hσ⟩ := h j hj
  exact ⟨_,hσ⟩

include E in
theorem unit_diff (u : Word n) (j : I) (hj : j ≠ H.unit) :
    P.offset u H.unit ≠ P.offset u j := by
  obtain ⟨x,hx⟩ := E.even u
  obtain ⟨A,ha,_,h⟩ := E.expand u
  obtain ⟨σ,hσ,eq⟩ := h j hj
  rw [hx,eq]
  intro hh
  have ht := mul_left_cancel₀ E.nonzero hh
  have := ha j j
  rcases hσ with rfl|rfl <;> norm_num at ht <;> omega

include E in
theorem distinct (u : Word n) : Function.Injective (P.offset u) := by
  intro i j he
  by_cases hi : i = H.unit
  · subst i
    exact by_contra fun h => E.unit_diff u j (Ne.symm h) he
  by_cases hj : j = H.unit
  · subst j
    exact (E.unit_diff u i hi he.symm).elim
  obtain ⟨A,ha,hs,h⟩ := E.expand u
  obtain ⟨σ,hσ,eq⟩ := h i hi
  obtain ⟨τ,hτ,eq'⟩ := h j hj
  rw [eq,eq'] at he
  have ht := mul_left_cancel₀ E.nonzero he
  have := ha i j
  apply hs
  rcases hσ with rfl|rfl <;> rcases hτ with rfl|rfl <;> norm_num at ht <;> omega

end Encoded

namespace Base
variable {p : ℤ} (B : Base n) (P : Displacements n H)
variable (hc : B.clear P) (hb : Function.Injective fun u => (B.spectrum u).residue p)
    (E : Encoded P p)

def resolve [DecidableRel (B.graph P).Adj] (hc : B.clear P)
    (hb : Function.Injective fun u => (B.spectrum u).residue p)
    (E : Encoded P p) : Resolution (B.graph P) where
  basis := H.standard.walsh n
  block := B.block P
  action x u i j := by
    rw [B.adjacency P hc]
    exact B.action P x u i j
  good u := by
    have hg : (B.block P u).Good := B.good u.1
    exact hg.valid
  unique := B.unique P hb E.divides E.distinct

open scoped Classical

include hc hb E in
/-- The full graph statement with the same hypotheses for every order.
The problem-specific input is a four-part base and the displacement data
with their two checkable spectral conditions. -/
theorem multiplication :
    Fintype.card (Site n I) = Fintype.card I * 2^(n+2) ∧
    (B.graph P).Connected ∧
    ((B.graph P).adjMatrix ℝ).charpoly.roots.Nodup ∧
    (∀ r ∈ ((B.graph P).adjMatrix ℝ).charpoly.roots, (minpoly ℚ r).natDegree = 4) ∧
    ∃! M : Matrix (Site n I) (Site n I) ℝ, (∀ u v, Tendsto (fun T : ℝ =>
      (∫ t in 0..T, ‖NormedSpace.exp (((t : ℂ) * Complex.I) • (B.graph P).adjMatrix ℂ) u v‖ ^ 2)
        / T) atTop (𝓝 (M u v))) ∧ M.rank = 2 ∧ (univ.image M.row).card = 4 := by
  let h := (B.resolve P hc hb E).proof (Word.zero n,H.unit)
  refine ⟨?_,h.connected,h.simple_roots,h.quartic,?_⟩
  · simp only [Site,Part,Fintype.card_prod,Word.card,Fintype.card_fin,pow_add]
    ring
  · rw [← walk_property]
    exact ⟨h.rank,h.state_count⟩

end Base
end A57.Witness
end
