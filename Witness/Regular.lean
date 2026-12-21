import Witness.Doubles

/-!
# A family with repeated roots at every binary exponent from 51
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Matrix Finset SpectralMixing Filter Topology
open scoped Classical
namespace Double

def Regular (n m : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V), Fintype.card V = n ∧
    ∃ G : SimpleGraph V, G.Connected ∧ (∀ x y, G.degree x = G.degree y) ∧
      ¬(G.adjMatrix ℝ).charpoly.roots.Nodup ∧
      (∃ S : Finset ℝ, S.card = m ∧ ∀ z ∈ S,
        (G.adjMatrix ℝ).charpoly.rootMultiplicity z = 2) ∧
      ∃! M : Matrix V V ℝ, (∀ u v, Tendsto (fun T : ℝ =>
        (∫ t in 0..T, ‖NormedSpace.exp (((t : ℂ) * Complex.I) • G.adjMatrix ℂ) u v‖ ^ 2)
          / T) atTop (𝓝 (M u v))) ∧ M.rank = 2 ∧ (univ.image M.row).card = 2

theorem family (r c : ℕ) (hr : 23 ≤ r) (hc : 2 ≤ c) (hc' : c ≤ 3) :
    Regular (2^(2*r+c+3)) (3*2^(r+c)) := by
  let B : Design r c := ⟨hr,hc,hc'⟩
  refine ⟨Vertex r c,inferInstance,inferInstance,size r c,B.graph,
    B.connected,B.regular,B.repeated,B.double_roots,?_⟩
  · rw [← walk_property]
    exact ⟨B.rank,B.state_count⟩

theorem powers (d : ℕ) (hd : 51 ≤ d) : Regular (2^d) (3*2^(d/2)) := by
  let c := 3-d%2
  let r := (d-5)/2
  have h1 : d = 2*r+c+3 := by unfold r c; omega
  have h2 : d/2 = r+c := by unfold r c; omega
  rw [h2,h1]
  exact family r c (by unfold r; omega) (by unfold c; omega) (by unfold c; omega)

end Double
end A57.Witness
end
