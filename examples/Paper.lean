import Witness

/-!
Restate the main claims of the paper using the actual time integral.
These tests elaborate against the public theorems. A change in the order
bound, a lost spectral conclusion or an extra assumption should fail here.
-/

set_option autoImplicit false
noncomputable section
namespace PaperChecks
open scoped Classical
open Matrix Finset Filter Topology
open A57 A57.Witness

def Limit {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (M : Matrix V V ℝ) : Prop :=
  ∀ x y, Tendsto (fun T : ℝ =>
    (∫ t in 0..T, ‖NormedSpace.exp (((t : ℂ) * Complex.I) • G.adjMatrix ℂ) x y‖ ^ 2)
      / T) atTop (𝓝 (M x y))

def Works (n : ℕ) : Prop :=
  ∃ G : SimpleGraph (Fin n), G.Connected ∧
    ∃! M : Matrix (Fin n) (Fin n) ℝ, Limit G M ∧ M.rank = 2

theorem toWalk (n : ℕ) : Works n ↔ Questions.Occurs n :=
  (which_orders n).symm.trans (Questions.count_test n).symm

-- Questions 1 and 2, for the same graph and the actual integral.
example :
    Fintype.card Vertex = 131072 ∧ Example.graph.Connected ∧
    (Example.graph.adjMatrix ℝ).charpoly.roots.Nodup ∧
    (∀ r ∈ _root_.spectrum ℝ (Example.graph.adjMatrix ℝ), (minpoly ℚ r).natDegree = 4) ∧
    (∀ x : Vertex, Example.graph.degree x = ![43733,43709,43715,43727] x.2) ∧
    ∃! M : Matrix Vertex Vertex ℝ, Limit Example.graph M ∧ M.rank = 2 ∧
      (univ.image M.row).card = 4 ∧
      (∀ x y : Vertex, M.row x = M.row y ↔ x.2 = y.2) ∧
      (∀ x, (univ.filter fun y => M.row y = M.row x).card = 32768) := by
  obtain ⟨hn,hc,hr,hs,hsim,hd,hrow,hsize,hval⟩ := Questions.four_and_four
  refine ⟨hn,hc,hsim,?_,hval,?_⟩
  · intro r h
    rw [mem_spectrum_iff_isRoot_charpoly, ← Polynomial.mem_roots
      (Example.graph.adjMatrix ℝ).charpoly_monic.ne_zero] at h
    exact hd r h
  · unfold Limit
    rw [← walk_property]
    exact ⟨hr,hs,hrow,hsize⟩

-- Theorem D gives the unbounded version of Questions 1 and 2.
example (r d : ℕ) (hr : 43 ≤ r) (hd : Odd d) :
    ∃ k₀, ∀ k ≥ k₀, ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V),
      Fintype.card V = d*2^k ∧ ∃ G : SimpleGraph V, G.Connected ∧
        (∀ x y, G.degree x = G.degree y) ∧ (G.adjMatrix ℝ).charpoly.roots.Nodup ∧
        (∃ t ∈ (G.adjMatrix ℝ).charpoly.roots, (minpoly ℚ t).natDegree = 2^r) ∧
        ∃! M : Matrix V V ℝ, Limit G M ∧ M.rank = 2 ∧ (univ.image M.row).card = 2^r ∧
          ∀ u, (univ.filter fun v => M.row v = M.row u).card * 2^r = d*2^k :=
  prescribed_states r d hr hd

-- Question 3. The graph may have additional double roots outside S.
example (k : ℕ) (hk : 51 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V), Fintype.card V = 2^k ∧
      ∃ G : SimpleGraph V, G.Connected ∧ (∀ x y, G.degree x = G.degree y) ∧
        (∃ S : Finset ℝ, S.card = 3*2^(k/2) ∧
          ∀ r ∈ S, (G.adjMatrix ℝ).charpoly.rootMultiplicity r = 2) ∧
        ∃! M : Matrix V V ℝ, Limit G M ∧ M.rank = 2 ∧ (univ.image M.row).card = 2 := by
  obtain ⟨V,hf,hd,hn,G,hc,hg,_,hroots,hlim⟩ := Questions.beyond_cycle k hk
  exact ⟨V,hf,hd,hn,G,hc,hg,hroots,hlim⟩

-- Theorem 3. Every order in one of the three families has an example with these extra properties.
example (n : ℕ) (h : (∃ k : ℕ, 2 ≤ k ∧ n = 2^k) ∨ (∃ k : ℕ, 6 ≤ k ∧ n = 3*2^k) ∨
    (∃ k : ℕ, 7 ≤ k ∧ n = 5*2^k)) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V), Fintype.card V = n ∧
      ∃ G : SimpleGraph V, G.Connected ∧
        (G.adjMatrix ℝ).charpoly.roots.Nodup ∧
        (∀ r ∈ _root_.spectrum ℝ (G.adjMatrix ℝ), (minpoly ℚ r).natDegree = 2) ∧
        ∃! M : Matrix V V ℝ, Limit G M ∧ M.rank = 2 ∧ (univ.image M.row).card = 2 ∧
          (∀ x, (univ.filter fun y => M.row y = M.row x).card * 2 = n) ∧
          ∀ x y, M.row x = M.row y ↔ G.degree x = G.degree y := by
  rcases h with ⟨k,hk,rfl⟩|⟨k,hk,rfl⟩|⟨k,hk,rfl⟩
  · obtain ⟨V,hf,hd,hn,G,hc,_,_,_,hM⟩ := powers_of_two k hk
    exact ⟨V,hf,hd,hn,G,hc,hM⟩
  · exact (three_orders k hk).1
  · exact (five_orders k hk).1

-- Theorem 4. No assumptions on Hadamard orders.
example (d k : ℕ) (hd : Odd d) (hk : 7 * Nat.clog 2 d + 17 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V), Fintype.card V = d * 2^k ∧
      ∃ G : SimpleGraph V, G.Connected ∧
        (G.adjMatrix ℝ).charpoly.roots.Nodup ∧
        (∀ r ∈ (G.adjMatrix ℝ).charpoly.roots, (minpoly ℚ r).natDegree = 4) ∧
        ∃! M : Matrix V V ℝ, Limit G M ∧ M.rank = 2 ∧ (univ.image M.row).card = 4 :=
  Witness.all_orders d k hd hk

example (k : ℕ) : Works (2^k) ↔ 2 ≤ k :=
  (toWalk _).trans (Questions.binary k)
example : Works 4 := (toWalk _).mpr ((Questions.binary 2).mpr (by decide))
example : Works 192 := (toWalk _).mpr (Questions.triple 6 (by decide))
example : Works 640 := (toWalk _).mpr (Questions.quintuple 7 (by decide))
example : Works 1280 := (toWalk _).mpr (Questions.quintuple 8 (by decide))
example : Witness.Double.Regular (2^51) 100663296 := Questions.beyond_cycle 51 (by decide)

example (d k : ℕ) (hd : Odd d) :
    Works (d*2^k) ↔ k ∉ (range (if d = 1 then 2 else if d = 3 then 6
      else if d = 5 then 7 else 7 * Nat.clog 2 d + 17)).filter fun j => ¬ 0 < Sizes.number (d*2^j) 2 :=
  (toWalk _).trans (Questions.orders d k hd)

-- Theorem X. A single starting table covers both parities from exponent two.
example {X : Type} [Fintype X] [DecidableEq X] (P : TwoLayer.Seed X)
    (j : ℕ) (hj : 2 ≤ j) :
    TwoLayer.Achieved (Fintype.card X * 2^j) :=
  (P.series j hj).1

section Restrictions
open SpectralMixing
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : Matrix V V ℝ}

-- Use the integral on page 1 for the hypotheses of the converse results.
theorem average_eq (h : Limit G M) : M = timeAverage G := by
  rw [timeAverage_eq]
  ext u v
  exact tendsto_nhds_unique (h u v) (by
    simpa only [Complex.normSq_eq_norm_sq, div_eq_inv_mul] using continuous_time_limit G u v)

-- Theorem G is a lower bound for further examples with a repeated root.
example (hc : G.Connected) (hl : Limit G M) (hr : M.rank = 2)
    (ht : ¬ (G.adjMatrix ℝ).charpoly.roots.Nodup) (hn : Fintype.card V < 128) :
    Nonempty (G ≃g SimpleGraph.cycleGraph 4) := by
  rw [average_eq hl] at hr
  exact (repeated_gap hc hr ht).resolve_right (Nat.not_le.mpr hn)

-- Theorem T, as used at the end of the overview.
example (hc : G.Connected) (hl : Limit G M) (hr : M.rank = 2)
    (hn : 11 ≤ Fintype.card V) (ho : Odd (Fintype.card V)) :
    4 ≤ (univ.image M.row).card ∧ (G.adjMatrix ℝ).charpoly.roots.Nodup ∧
      Nat.card (A57.Order.symmetries G) = 1 := by
  rw [average_eq hl] at hr ⊢
  obtain ⟨hs,hr',ha,_⟩ := odd_constraints hc hr hn ho
  exact ⟨hs,hr',ha⟩

-- Theorem Y requires *every* root to have degree equal to the number of states.
example (hc : G.Connected) (hl : Limit G M) (hr : M.rank = 2)
    (hd : ∀ r ∈ _root_.spectrum ℝ (G.adjMatrix ℝ),
      (minpoly ℚ r).natDegree = (univ.image M.row).card) :
    ∃ m, (m = 2 ∨ 4 ∣ m) ∧ Fintype.card V = (univ.image M.row).card * m ∧
      ∀ v, (univ.filter fun u => M.row u = M.row v).card = m := by
  rw [average_eq hl] at hr hd ⊢
  exact full_degree_order hc hr hd

example (hc : G.Connected) (hl : Limit G M) (hr : M.rank = 2)
    (hs : (univ.image M.row).card = 4)
    (hd : ∀ r ∈ _root_.spectrum ℝ (G.adjMatrix ℝ), (minpoly ℚ r).natDegree = 4) :
    Fintype.card V = 8 ∨ 16 ∣ Fintype.card V := by
  rw [average_eq hl] at hr hs
  exact quartic_order hc hr hs hd

-- Theorem Z assumes two states and excludes integer eigenvalues.
example (hc : G.Connected) (hl : Limit G M) (hr : M.rank = 2)
    (hs : (univ.image M.row).card = 2)
    (hz : ∀ z : ℤ, (z : ℝ) ∉ _root_.spectrum ℝ (G.adjMatrix ℝ)) :
    (Fintype.card V = 4 ∨ Fintype.card V = 8 ∨ 16 ∣ Fintype.card V) ∧
    ∀ v, 2 * (univ.filter fun u => M.row u = M.row v).card = Fintype.card V := by
  rw [average_eq hl] at hr hs ⊢
  simp only [Matrix.mem_spectrum_iff_isRoot_charpoly] at hz
  exact ⟨quadratic_order hc hr hs.le hz, quadratic_classes hc hr hs.le hz⟩

-- Theorem N. No assumption on the eigenvalues.
example (hc : G.Connected) (hl : Limit G M) (hr : M.rank = 2)
    (hn : 11 ≤ Fintype.card V) (hs : (univ.image M.row).card = 2) :
    ∃ p q s : ℕ, (∃ u v, M.row u ≠ M.row v ∧
        (univ.filter fun w => M.row w = M.row u).card = p ∧
        (univ.filter fun w => M.row w = M.row v).card = q) ∧
      0 < p ∧ 0 < q ∧ 4 ∣ p ∧ 4 ∣ q ∧ p+q = Fintype.card V ∧
      Fintype.card V ≤ s + 2 + 2 * ((Nat.gcd p q)^2 / 4) ∧
      s * (s^2-1) ≤ 3 * (Fintype.card V * (Fintype.card V - 1)) := by
  rw [average_eq hl] at hr hs ⊢
  exact Signs.two_state_sizes hc hr hn hs.le

example (r : ℕ) (hp : r.Prime) (h5 : 5 ≤ r) (hn : Fintype.card V = 4*r)
    (hc : G.Connected) (hl : Limit G M) (hr : M.rank = 2) :
    3 ≤ (univ.image M.row).card := by
  rw [average_eq hl] at hr ⊢
  exact prime_order hp h5 hn hc hr

-- Theorem K. Equal classes from order 11 through 128, for every spectrum.
example (hc : G.Connected) (hl : Limit G M) (hr : M.rank = 2)
    (hn : 11 ≤ Fintype.card V) (hN : Fintype.card V ≤ 128)
    (hs : (univ.image M.row).card = 2) :
    ∃ m : ℕ, 4 ∣ m ∧ Fintype.card V = 2*m ∧
      ∀ v, (univ.filter fun u => M.row u = M.row v).card = m := by
  rw [average_eq hl] at hr hs ⊢
  exact Signs.two_state_equal hc hr hn hN hs.le

example (hn : 11 ≤ Fintype.card V) (hN : Fintype.card V ≤ 128)
    (h8 : ¬ 8 ∣ Fintype.card V)
    (hc : G.Connected) (hl : Limit G M) (hr : M.rank = 2) :
    3 ≤ (univ.image M.row).card := by
  rw [average_eq hl] at hr ⊢
  exact eight_or_three hn hN h8 hc hr

end Restrictions
end PaperChecks
end
