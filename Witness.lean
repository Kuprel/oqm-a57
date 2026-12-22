import A57.Hankel
import A57.Gap
import A57.Sizes
import A57.Sizes.Simple
import A57.Parity
import A57.Peak
import A57.Triple
import A57.Spin
import A57.Parts
import A57.Lift
import A57.Powers
import A57.Questions
import A57.Sixteen
import A57.PrimeOrders
import A57.Equal
import Witness.Exponents
import Witness.Regular

/-!
# Rank-two graphs with quartic spectra or double roots

The five connection sets are given explicitly in Witness.Example. The
finite calculation is proved by reduction in the kernel. The second result
uses the uniform constructions in Witness.Infinite. The next two improve
the sufficient exponent using three shorter words. The counting result
uses independent odd factors in Witness.Exponents. The last one is
independent of the quartic construction and uses Witness.Regular.
-/
set_option autoImplicit false
noncomputable section
namespace A57
open SpectralMixing Witness Matrix Finset Filter Topology
open scoped Classical

/-- A regular graph has an integral eigenvalue. With all roots quartic,
the two-dimensional average therefore separates precisely the vertex degrees. -/
theorem quartic_valencies {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hc : G.Connected)
    (hr : (timeAverage G).rank = 2)
    (hd : ∀ r ∈ (G.adjMatrix ℝ).charpoly.roots, (minpoly ℚ r).natDegree = 4) :
    (univ.image (fun w => G.degree w)).card = (univ.image (timeAverage G).row).card := by
  obtain ⟨u⟩ := hc.nonempty
  have hn : ¬ ∀ v, G.degree v = G.degree u := by
    intro h
    have hm : (G.adjMatrix ℚ).map (algebraMap ℚ ℝ) = G.adjMatrix ℝ := by
      ext i j
      by_cases hij : G.Adj i j <;> simp [SimpleGraph.adjMatrix_apply,hij]
    have hp := (Order.regular_root hc h).map (f := algebraMap ℚ ℝ)
    rw [← Matrix.charpoly_map,hm] at hp
    have he := hd _ ((Polynomial.mem_roots (G.adjMatrix ℝ).charpoly_monic.ne_zero).mpr hp)
    rw [minpoly.eq_X_sub_C,Polynomial.natDegree_X_sub_C] at he
    contradiction
  obtain ⟨v,hv⟩ := not_forall.mp hn
  rw [timeAverage_eq] at hr ⊢
  obtain ⟨c,_,h⟩ := degree_formula G hv hr
  have same (a b : V) : (averageMixing G).row a = (averageMixing G).row b ↔
      G.degree a = G.degree b := by
    constructor
    · intro he
      by_contra ne
      let D := modes (adjacency_hermitian G)
      have hs := D.separation (D.degree_distinct ne)
      have eq (w) : D.mixing a w = D.mixing b w := congrFun he w
      rw [eq,eq] at hs
      linarith
    · intro he
      funext w
      change averageMixing G a w = averageMixing G b w
      rw [h,h]
      simp only [centeredDegree,he]
  choose rep hrep using fun d (h : d ∈ univ.image (fun w => G.degree w)) =>
    show ∃ x, G.degree x = d from (mem_image.mp h).imp fun _ hx => hx.2
  apply card_bij (fun d h => (averageMixing G).row (rep d h))
  · exact fun _ _ => mem_image_of_mem _ (mem_univ _)
  · intro i hi j hj he
    exact (hrep i hi).symm.trans (((same _ _).mp he).trans (hrep j hj))
  · intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    exact ⟨_,mem_image_of_mem (fun w => G.degree w) (mem_univ x),(same _ _).mpr (hrep _ _)⟩

/-- The four distinct vertex degrees and the four average states in Theorem Q. -/
theorem four_state_powers (k : ℕ) (hk : 17 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V), Fintype.card V = 2^k ∧
      ∃ G : SimpleGraph V, G.Connected ∧ (univ.image (fun w => G.degree w)).card = 4 ∧
        (G.adjMatrix ℝ).charpoly.roots.Nodup ∧
        (∀ r ∈ (G.adjMatrix ℝ).charpoly.roots, (minpoly ℚ r).natDegree = 4) ∧
        ∃! M : Matrix V V ℝ, (∀ u v, Tendsto (fun T : ℝ =>
          (∫ t in 0..T, ‖NormedSpace.exp (((t : ℂ) * Complex.I) • G.adjMatrix ℂ) u v‖ ^ 2) / T)
          atTop (𝓝 (M u v))) ∧ M.rank = 2 ∧ (univ.image M.row).card = 4 := by
  obtain ⟨V,_,_,hn,G,hc,hs,hd,hM⟩ := Witness.all_powers k hk
  refine ⟨V,_,_,hn,G,hc,?_,hs,hd,hM⟩
  rw [← walk_property] at hM
  exact (quartic_valencies hc hM.1 hd).trans hM.2

/-- For each odd part the conclusion holds at every sufficiently large
exponent, with an explicit bound. There are no hypotheses on a graph,
a spectrum, a sign pattern or the existence of auxiliary matrices. -/
theorem four_state_orders (d k : ℕ) (hd : Odd d)
    (hk : 7 * Nat.clog 2 d + 17 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V), Fintype.card V = d * 2^k ∧
      ∃ G : SimpleGraph V, G.Connected ∧
        (G.adjMatrix ℝ).charpoly.roots.Nodup ∧
        (∀ r ∈ (G.adjMatrix ℝ).charpoly.roots, (minpoly ℚ r).natDegree = 4) ∧
        ∃! M : Matrix V V ℝ, (∀ u v, Tendsto (fun T : ℝ =>
          (∫ t in 0..T, ‖NormedSpace.exp (((t : ℂ) * Complex.I) • G.adjMatrix ℂ) u v‖ ^ 2) / T)
          atTop (𝓝 (M u v))) ∧ M.rank = 2 ∧ (univ.image M.row).card = 4 :=
  Witness.all_orders d k hd hk

/-- An improved bound for general odd parts, including the intermediate
range. Here g is the upper binary logarithm of the odd part. -/
theorem four_state_bound (d k : ℕ) (hd : Odd d)
    (hk : (let g := Nat.clog 2 d
           if g ≤ 15 then 7*g+17 else
             if g ≤ 23 then 144-g else 3*g+18+2*((2*g+2)/3)) ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V), Fintype.card V = d * 2^k ∧
      ∃ G : SimpleGraph V, G.Connected ∧
        (G.adjMatrix ℝ).charpoly.roots.Nodup ∧
        (∀ r ∈ (G.adjMatrix ℝ).charpoly.roots, (minpoly ℚ r).natDegree = 4) ∧
        ∃! M : Matrix V V ℝ, (∀ u v, Tendsto (fun T : ℝ =>
          (∫ t in 0..T, ‖NormedSpace.exp (((t : ℂ) * Complex.I) • G.adjMatrix ℂ) u v‖ ^ 2) / T)
          atTop (𝓝 (M u v))) ∧ M.rank = 2 ∧ (univ.image M.row).card = 4 := by
  apply JointLift.improved hd
  rw [JointLift.formula]
  exact hk

/-- For each positive error the only lower bound on d concerns its
binary length. Every exponent above the indicated line works. -/
theorem four_state_asymptotic (ε : ℝ) (he : 0 < ε) :
    ∃ G : ℕ, ∀ d k : ℕ, Odd d → G ≤ Nat.clog 2 d →
      (5/3+ε)*(Nat.clog 2 d:ℝ) ≤ k →
        ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V), Fintype.card V = d * 2^k ∧
          ∃ G : SimpleGraph V, G.Connected ∧
            (G.adjMatrix ℝ).charpoly.roots.Nodup ∧
            (∀ r ∈ (G.adjMatrix ℝ).charpoly.roots, (minpoly ℚ r).natDegree = 4) ∧
            ∃! M : Matrix V V ℝ, (∀ u v, Tendsto (fun T : ℝ =>
              (∫ t in 0..T, ‖NormedSpace.exp (((t : ℂ) * Complex.I) • G.adjMatrix ℂ) u v‖ ^ 2) / T)
              atTop (𝓝 (M u v))) ∧ M.rank = 2 ∧ (univ.image M.row).card = 4 :=
  JointLift.asymptotic ε he

/-- A lower bound on the number of *distinct orders* below each sufficiently
large cutoff. No bound on the odd part of the cutoff is required. -/
theorem four_state_count (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X → ∃ S : Finset ℕ,
      (X:ℝ)^(2/3-ε) ≤ (S.card:ℝ) ∧ ∀ k ∈ S, k ≤ X ∧
        ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V), Fintype.card V = k ∧
          ∃ G : SimpleGraph V, G.Connected ∧
            (G.adjMatrix ℝ).charpoly.roots.Nodup ∧
            (∀ r ∈ (G.adjMatrix ℝ).charpoly.roots, (minpoly ℚ r).natDegree = 4) ∧
            ∃! M : Matrix V V ℝ, (∀ u v, Tendsto (fun T : ℝ =>
              (∫ t in 0..T, ‖NormedSpace.exp (((t : ℂ) * Complex.I) • G.adjMatrix ℂ) u v‖ ^ 2) / T)
              atTop (𝓝 (M u v))) ∧ M.rank = 2 ∧ (univ.image M.row).card = 4 :=
  Witness.Many.many ε he

/-- Repeated eigenvalues beyond the four-cycle, for every exponent from 51.
The finite set certifies a lower bound on the number of distinct double roots. -/
theorem repeated_orders (d : ℕ) (hd : 51 ≤ d) :
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V), Fintype.card V = 2^d ∧
    ∃ G : SimpleGraph V, G.Connected ∧ (∀ x y, G.degree x = G.degree y) ∧
      ¬(G.adjMatrix ℝ).charpoly.roots.Nodup ∧
      (∃ S : Finset ℝ, S.card = 3*2^(d/2) ∧ ∀ z ∈ S,
        (G.adjMatrix ℝ).charpoly.rootMultiplicity z = 2) ∧
      ∃! M : Matrix V V ℝ, (∀ u v, Tendsto (fun T : ℝ =>
        (∫ t in 0..T, ‖NormedSpace.exp (((t : ℂ) * Complex.I) • G.adjMatrix ℂ) u v‖ ^ 2)
          / T) atTop (𝓝 (M u v))) ∧ M.rank = 2 ∧ (univ.image M.row).card = 2 :=
  Witness.Double.powers d hd

end A57
end
