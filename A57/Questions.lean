import Witness.Conclusion
import Witness.Infinite
import Witness.Regular
import A57.Powers
import A57.Twelve

/-!
# The four questions in the review of A57

The first result uses the five masks on page 3. The full walk statements
are four_state_witness, Double.Regular, powers_of_two, three_orders and all_orders.
The last theorem leaves only a finite set of exponents to test per odd part.
It makes no claim about the efficiency of computing those tests.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Questions
open SpectralMixing Witness
open scoped Classical

/-- The rows of this specific graph are equal exactly within each layer. -/
theorem four_and_four :
    Fintype.card Vertex = 131072 ∧ Example.graph.Connected ∧
    (timeAverage Example.graph).rank = 2 ∧
    (Finset.univ.image (timeAverage Example.graph).row).card = 4 ∧
    (Example.graph.adjMatrix ℝ).charpoly.roots.Nodup ∧
    (∀ r ∈ (Example.graph.adjMatrix ℝ).charpoly.roots, (minpoly ℚ r).natDegree = 4) ∧
    (∀ x y : Vertex, (timeAverage Example.graph).row x = (timeAverage Example.graph).row y ↔
      x.2 = y.2) ∧
    (∀ x : Vertex, (Finset.univ.filter fun y => (timeAverage Example.graph).row y =
      (timeAverage Example.graph).row x).card = 32768) ∧
    (∀ x : Vertex, Example.graph.degree x = ![43733,43709,43715,43727] x.2) := by
  obtain ⟨hc,hr,hs,hn,hd⟩ := Example.solution
  refine ⟨Witness.order,hc,hr,hs,hn,hd,Example.valid.states,?_,Example.degrees⟩
  intro x
  have he := layer_size (timeAverage Example.graph).row Example.valid.states x
  rw [Word.card] at he
  convert he using 2
  · ext v
    simp
  · decide

/-- The four-cycle is not the only example with a repeated eigenvalue. -/
theorem beyond_cycle (k : ℕ) (hk : 51 ≤ k) :
    Double.Regular (2^k) (3*2^(k/2)) :=
  Double.powers k hk

def Occurs (n : ℕ) : Prop :=
  ∃ G : SimpleGraph (Fin n), G.Connected ∧ (timeAverage G).rank = 2

theorem count_test (n : ℕ) : Occurs n ↔ 0 < Sizes.number n 2 :=
  (Sizes.positive n 2).symm

theorem binary (k : ℕ) : Occurs (2^k) ↔ 2 ≤ k :=
  (count_test _).trans (power_orders k)

theorem triple (k : ℕ) (hk : 6 ≤ k) : Occurs (3*2^k) :=
  (count_test _).mpr (three_orders k hk).2

/-- A sufficient exponent, without a claim of minimality. -/
def cutoff (d : ℕ) := if d = 1 then 2 else if d = 3 then 6 else 7 * Nat.clog 2 d + 17

theorem eventual (d k : ℕ) (hd : Odd d) (hk : cutoff d ≤ k) : Occurs (d*2^k) := by
  by_cases one : d = 1
  · subst d
    rw [one_mul]
    exact (binary k).mpr (by simpa [cutoff] using hk)
  by_cases three : d = 3
  · subst d
    exact triple k (by simpa [cutoff] using hk)
  obtain ⟨V,_,_,hn,G,hc,_,_,hm⟩ :=
    all_orders d k hd (by simpa [cutoff,one,three,threshold] using hk)
  rw [← walk_property] at hm
  exact (count_test _).mpr (TwoLayer.positive hn hc hm.1)

/-- Only exponents below the cutoff enter the finite set. -/
def exceptions (d : ℕ) : Finset ℕ :=
  (Finset.range (cutoff d)).filter fun k => ¬ 0 < Sizes.number (d*2^k) 2

theorem orders (d k : ℕ) (hd : Odd d) : Occurs (d*2^k) ↔ k ∉ exceptions d := by
  rw [exceptions, Finset.mem_filter, Finset.mem_range, ← count_test]
  by_cases h : cutoff d ≤ k
  · simp [eventual d k hd h, Nat.not_lt.mpr h]
  · simp [Nat.lt_of_not_ge h]

end A57.Questions
end
