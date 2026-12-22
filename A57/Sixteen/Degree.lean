import A57.Peak
import A57.Sixteen.Classes

/-!
# Orders when every eigenvalue has the largest possible degree

The degree of an eigenvalue is at most the number of distinct rows of
the average. If every eigenvalue attains this number, all classes have
one size. This size is two or a multiple of four.
-/
set_option autoImplicit false
noncomputable section
namespace A57
open Matrix Finset SpectralMixing A57.Order A57.Order.RootCode Peak
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A nonregular graph has two vertices with the same degree and state.
In the regular case the common degree itself is a rational eigenvalue. -/
theorem Peak.states_lt_order (hc : G.Connected) (hr : (timeAverage G).rank = 2)
    (hd : ∀ r ∈ _root_.spectrum ℝ (G.adjMatrix ℝ),
      (minpoly ℚ r).natDegree = (univ.image (timeAverage G).row).card) :
    (univ.image (timeAverage G).row).card < Fintype.card V := by
  obtain ⟨u⟩ := hc.nonempty
  by_cases reg : ∀ v, G.degree v = G.degree u
  · have hm : (G.adjMatrix ℚ).map (algebraMap ℚ ℝ) = G.adjMatrix ℝ := by
      ext v w
      by_cases e : G.Adj v w <;> simp [SimpleGraph.adjMatrix_apply, e]
    have he : (G.degree u : ℝ) ∈ _root_.spectrum ℝ (G.adjMatrix ℝ) := by
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly, ← hm, Matrix.charpoly_map]
      simpa using Polynomial.IsRoot.map (f := algebraMap ℚ ℝ) (regular_root hc reg)
    have h1 : (minpoly ℚ (G.degree u : ℝ)).natDegree = 1 :=
      minpoly.natDegree_eq_one_iff.mpr ⟨G.degree u, by simp⟩
    rw [← hd _ he, h1]
    exact (show 2 ≤ Fintype.card V from hr ▸ (timeAverage G).rank_le_card_width)
  push Not at reg
  obtain ⟨v, hv⟩ := reg
  exact nonregular_bound hc hr hv

theorem full_degree_order (hc : G.Connected) (hr : (timeAverage G).rank = 2)
    (hd : ∀ r ∈ _root_.spectrum ℝ (G.adjMatrix ℝ),
      (minpoly ℚ r).natDegree = (univ.image (timeAverage G).row).card) :
    ∃ m, (m = 2 ∨ 4 ∣ m) ∧
      Fintype.card V = (univ.image (timeAverage G).row).card * m ∧
      ∀ u, (univ.filter fun v => (timeAverage G).row v = (timeAverage G).row u).card = m := by
  obtain ⟨C, z, hz, h⟩ := A57.Order.recover G hc hr
  let D : Modes (G.adjMatrix ℝ) :=
    ⟨z,C.frame,C.orthogonal,mul_eq_one_comm.mp C.orthogonal,h.symm.trans (C.read_eq z)⟩
  have hroot (i : V) : z i ∈ _root_.spectrum ℝ (G.adjMatrix ℝ) := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly,← Polynomial.mem_roots
      (G.adjMatrix ℝ).charpoly_monic.ne_zero,D.roots_modes]
    exact Multiset.mem_map_of_mem _ (mem_univ_val i)
  have ha (i : V) : Hits hz i := by
    have e := hd (z i) (hroot i)
    rw [count_rows hz h] at e
    exact (energy_degree hz i).symm.trans e
  obtain ⟨h1,h2,h3⟩ := equal_classes hz ha
  refine ⟨(orbits C).card,?_,?_,fun u => ?_⟩
  · have hn := Peak.states_lt_order hc hr hd
    rw [count_rows hz h, h3] at hn
    have hm : 1 < (orbits C).card :=
      Nat.lt_of_mul_lt_mul_left (by rwa [mul_one])
    omega
  · rw [count_rows hz h]
    exact h3
  · have ht : (univ.filter fun v => (timeAverage G).row v = (timeAverage G).row u) =
        group hz (index hz u) := by
      ext v
      rw [Peak.member,mem_filter,rows_iff hz h,Subtype.ext_iff]
      exact and_iff_right (mem_univ v)
    rw [ht]
    exact h1 (index hz u)

/-- Four states with every eigenvalue quartic leave the order eight
and the multiples of sixteen. -/
theorem quartic_order (hc : G.Connected) (hr : (timeAverage G).rank = 2)
    (hs : (univ.image (timeAverage G).row).card = 4)
    (hd : ∀ r ∈ _root_.spectrum ℝ (G.adjMatrix ℝ), (minpoly ℚ r).natDegree = 4) :
    Fintype.card V = 8 ∨ 16 ∣ Fintype.card V := by
  obtain ⟨m,hm,hn,_⟩ := full_degree_order hc hr fun r he => (hd r he).trans hs.symm
  rw [hs] at hn
  omega

end A57
end
