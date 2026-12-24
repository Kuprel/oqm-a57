import A57.CoefficientExample
import A57.ScalarList
import A57.Reducible

/-!
# A57. Listing from the continuous-time walk

The catalogue statement joins a finite test for one given orthonormal
eigenbasis, the rational listing and the primitive distance-regular
conclusion. The test decides whether that basis occurs. It does not
classify the bases that occur.
All orders are included. No convergence, simple spectrum, integrality
of the eigenvalues or bound on the number of states is assumed.
-/
set_option autoImplicit false
noncomputable section
namespace A57
open Matrix
open SpectralMixing SpectralMixing.Layers.Exact Filter Topology
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {K : ℕ}

theorem rational_membership (hK : 245760 ≤ K) (X : Matrix V V ℚ) :
    X ∈ Compute.listAll V K ↔ liftMatrix X ∈ Order.emit V := by
  rw [← Compute.listed_eq V hK,Multiset.mem_toFinset,Multiset.mem_map]
  exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨Y,hY,he⟩ => lift_injective he ▸ hY⟩

omit [DecidableEq V] [Fintype V] in
theorem lift_adjacency (G : SimpleGraph V) [DecidableRel G.Adj] :
    liftMatrix (G.adjMatrix ℚ) = G.adjMatrix ℝ := by
  ext u v
  by_cases h : G.Adj u v <;> simp [liftMatrix,SimpleGraph.adjMatrix_apply,h]

theorem rational_walk (hK : 245760 ≤ K) (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjMatrix ℚ ∈ Compute.listAll V K ↔ G.Connected ∧
      ∃! M : Matrix V V ℝ, (∀ u v, Tendsto (fun T : ℝ =>
        (∫ t in 0..T, ‖NormedSpace.exp (((t : ℂ) * Complex.I) • G.adjMatrix ℂ) u v‖ ^ 2) / T)
        atTop (𝓝 (M u v))) ∧ M.rank = 2 := by
  rw [rational_membership hK,lift_adjacency,Order.physical]

theorem rational_outputs (hK : 245760 ≤ K) (X : Matrix V V ℚ) :
    X ∈ Compute.listAll V K ↔ ∃ G : SimpleGraph V, X = G.adjMatrix ℚ ∧ G.Connected ∧
      ∃! M : Matrix V V ℝ, (∀ u v, Tendsto (fun T : ℝ =>
        (∫ t in 0..T, ‖NormedSpace.exp (((t : ℂ) * Complex.I) • G.adjMatrix ℂ) u v‖ ^ 2) / T)
        atTop (𝓝 (M u v))) ∧ M.rank = 2 := by
  rw [rational_membership hK,Order.all_graphs]
  simp only [walk_rank_iff]
  constructor
  · rintro ⟨G,h,hc,hr⟩
    exact ⟨G,lift_injective (h.symm.trans (lift_adjacency G).symm),hc,hr⟩
  · rintro ⟨G,rfl,hc,hr⟩
    exact ⟨G,(lift_adjacency G).symm,hc,hr⟩

theorem which_bases (hK : 245760 ≤ K) (Q : Matrix V V ℝ) (hq : Qᵀ * Q = 1) :
    (Order.Shape Q ∧ (Order.geometry hq).Nonzero (Order.difference Q) ↔
      ∃ E ∈ Order.scalarList V, E.code.frame = Q) ∧
    ((∃ E ∈ Order.scalarList V, E.code.frame = Q) ↔
      ∃ Z T, (Z,T) ∈ Compute.records V K ∧ ∃ a : Search.Key (liftMatrix Z), a.Q = Q) ∧
    ((∃ Z T, (Z,T) ∈ Compute.records V K ∧ ∃ a : Search.Key (liftMatrix Z), a.Q = Q) ↔
      ∃ (G : SimpleGraph V) (D : Modes (G.adjMatrix ℝ)),
        G.Connected ∧ (∃! M : Matrix V V ℝ, (∀ u v, Tendsto (fun T : ℝ =>
          (∫ t in 0..T, ‖NormedSpace.exp (((t : ℂ) * Complex.I) • G.adjMatrix ℂ) u v‖ ^ 2) / T)
          atTop (𝓝 (M u v))) ∧ M.rank = 2) ∧ D.Split ∧ D.Q = Q) := by
  simp only [Order.coefficient_test Q hq,Order.scalarList_frames,Compute.frames hK,walk_rank_iff,
    iff_self, and_self]

/-- Arbitrary orthonormal eigenbases, including rotations of tied columns. -/
theorem arbitrary_basis (Q : Matrix V V ℝ) (hq : Qᵀ * Q = 1) :
    (∃ p : Order.Packet V, Order.OneBlock (Order.Packet.code p).frame Q (Order.Packet.value p)) ↔
      ∃ (G : SimpleGraph V) (D : Modes (G.adjMatrix ℝ)), G.Connected ∧
        (∃! M : Matrix V V ℝ, (∀ u v, Tendsto (fun T : ℝ =>
          (∫ t in 0..T, ‖NormedSpace.exp (((t : ℂ) * Complex.I) • G.adjMatrix ℂ) u v‖ ^ 2) / T)
          atTop (𝓝 (M u v))) ∧ M.rank = 2) ∧ D.Q = Q := by
  simp only [Order.all_bases hq,walk_rank_iff]

/-- All matrices from the scalar data, directly in the time-domain formulation. -/
theorem scalar_outputs (X : Matrix V V ℝ) :
    (∃ E ∈ Order.scalarList V, ∃ z ∈ E.code.selected, E.code.read z = X) ↔
      ∃ G : SimpleGraph V, G.adjMatrix ℝ = X ∧ G.Connected ∧
        ∃! M : Matrix V V ℝ, (∀ u v, Tendsto (fun T : ℝ =>
          (∫ t in 0..T, ‖NormedSpace.exp (((t : ℂ) * Complex.I) • G.adjMatrix ℂ) u v‖ ^ 2) / T)
          atTop (𝓝 (M u v))) ∧ M.rank = 2 := by
  simp only [Order.scalarList_graphs,walk_rank_iff]

/-- An obstruction on the characteristic polynomial over the rationals. -/
theorem factors (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected)
    (hr : ∃! M : Matrix V V ℝ, (∀ u v, Tendsto (fun T : ℝ =>
      (∫ t in 0..T, ‖NormedSpace.exp (((t : ℂ) * Complex.I) • G.adjMatrix ℂ) u v‖ ^ 2) / T)
      atTop (𝓝 (M u v))) ∧ M.rank = 2) :
    ¬Irreducible (G.adjMatrix ℚ).charpoly :=
  Order.reducible hc ((walk_rank_iff G 2).mpr hr)

/-- A57 on any finite vertex set. In order the clauses describe the
split and arbitrary bases, every matrix within one family, the full scalar
construction, the quotient by isomorphism, the rational list from the
vertex set alone, and the primitive case. -/
theorem catalogue (V : Type*) [Fintype V] [DecidableEq V] :
    (∀ (Q : Matrix V V ℝ) (hq : Qᵀ * Q = 1),
      (Order.Shape Q ∧ (Order.geometry hq).Nonzero (Order.difference Q) ↔
        ∃ E ∈ Order.scalarList V, E.code.frame = Q) ∧
      ((∃ E ∈ Order.scalarList V, E.code.frame = Q) ↔
        ∃ Z T, (Z,T) ∈ Compute.records V 245760 ∧ ∃ a : Search.Key (liftMatrix Z), a.Q = Q) ∧
      ((∃ Z T, (Z,T) ∈ Compute.records V 245760 ∧ ∃ a : Search.Key (liftMatrix Z), a.Q = Q) ↔
        ∃ (G : SimpleGraph V) (D : Modes (G.adjMatrix ℝ)),
          G.Connected ∧ (∃! M : Matrix V V ℝ, (∀ u v, Tendsto (fun T : ℝ =>
            (∫ t in 0..T, ‖NormedSpace.exp (((t : ℂ) * Complex.I) • G.adjMatrix ℂ) u v‖ ^ 2) / T)
            atTop (𝓝 (M u v))) ∧ M.rank = 2) ∧ D.Split ∧ D.Q = Q)) ∧
    (∀ (Q : Matrix V V ℝ) (_ : Qᵀ * Q = 1),
      (∃ p : Order.Packet V, Order.OneBlock (Order.Packet.code p).frame Q (Order.Packet.value p)) ↔
        ∃ (G : SimpleGraph V) (D : Modes (G.adjMatrix ℝ)), G.Connected ∧
          (∃! M : Matrix V V ℝ, (∀ u v, Tendsto (fun T : ℝ =>
            (∫ t in 0..T, ‖NormedSpace.exp (((t : ℂ) * Complex.I) • G.adjMatrix ℂ) u v‖ ^ 2) / T)
            atTop (𝓝 (M u v))) ∧ M.rank = 2) ∧ D.Q = Q) ∧
    (∀ (E : Order.Diagram V) (X : Matrix V V ℝ),
      X ∈ E.code.selected.image E.code.read ↔
        ∃ (G : SimpleGraph V) (D : Modes (G.adjMatrix ℝ)),
          G.adjMatrix ℝ = X ∧ G.Connected ∧ (timeAverage G).rank = 2 ∧ D.Split ∧
          D.Q = E.code.frame) ∧
    (∀ X : Matrix V V ℝ,
      (∃ E ∈ Order.scalarList V, ∃ z ∈ E.code.selected, E.code.read z = X) ↔
        ∃ G : SimpleGraph V, G.adjMatrix ℝ = X ∧ G.Connected ∧
          ∃! M : Matrix V V ℝ, (∀ u v, Tendsto (fun T : ℝ =>
            (∫ t in 0..T, ‖NormedSpace.exp (((t : ℂ) * Complex.I) • G.adjMatrix ℂ) u v‖ ^ 2) / T)
            atTop (𝓝 (M u v))) ∧ M.rank = 2) ∧
    Function.Bijective (Order.Packet.realize V) ∧
    (∀ X : Matrix V V ℚ, X ∈ Compute.listAll V 245760 ↔
      ∃ G : SimpleGraph V, X = G.adjMatrix ℚ ∧ G.Connected ∧
        ∃! M : Matrix V V ℝ, (∀ u v, Tendsto (fun T : ℝ =>
          (∫ t in 0..T, ‖NormedSpace.exp (((t : ℂ) * Complex.I) • G.adjMatrix ℂ) u v‖ ^ 2) / T)
          atTop (𝓝 (M u v))) ∧ M.rank = 2) ∧
    (∀ (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected →
      (∀ x y x' y', G.dist x y = G.dist x' y' → ∀ i j : ℕ,
        (Finset.univ.filter (fun z => G.dist x z = i ∧ G.dist y z = j)).card =
        (Finset.univ.filter (fun z => G.dist x' z = i ∧ G.dist y' z = j)).card) →
      (∀ r, 0 < r → r ≤ G.diam →
        (SimpleGraph.fromRel (fun x y => G.dist x y = r)).Connected) →
      ∃! M : Matrix V V ℝ, (∀ u v, Tendsto (fun T : ℝ =>
        (∫ t in 0..T, ‖NormedSpace.exp (((t : ℂ) * Complex.I) • G.adjMatrix ℂ) u v‖ ^ 2) / T)
        atTop (𝓝 (M u v))) ∧ M.rank = if Fintype.card V = 2 then 1 else Fintype.card V) :=
  ⟨which_bases le_rfl,arbitrary_basis,Order.all_for_basis,scalar_outputs,
    Order.Packet.bijection V,rational_outputs le_rfl,fun G _ => primitive_walk G⟩

/-- Correctness and work of the same executable listing. The price
counts repeated visits. The comparison applies to every choice of one
representative per connected class, even with an extra n^(d*n) factor. -/
theorem listing (K : ℕ) (hK : 245760 ≤ K) :
    (∀ n, ((Compute.listAll (Fin n) K).map liftMatrix).toFinset = Order.emit (Fin n)) ∧
    (∀ n, (Compute.listAll (Fin n) K).card ≤ Compute.work (Fin n) K) ∧
    (∀ n ≥ 2, (Compute.work (Fin n) K)^245760 ≤
      (Compute.factor n K)^245760 * 2^(122879*n*n + 123264*n)) ∧
    (∃ c : ℕ, ∀ n ≥ 2,
      (Compute.work (Fin n) K)^245760 ≤ n^(c*n) * 2^(122879*n*n)) ∧
    (∀ d : ℕ, ∃ N, ∀ n ≥ N, ∀ C : Finset (SimpleGraph (Fin n)),
      (∀ G : SimpleGraph (Fin n), G.Connected → ∃ H ∈ C, Nonempty (G ≃g H)) →
      Compute.work (Fin n) K * n^(d*n) < C.card) := by
  refine ⟨fun n => Compute.listed_eq (Fin n) hK,fun n => Compute.list_length _ _,?_,
    Compute.leading K,Compute.fewer_than_census K⟩
  intro n hn
  simpa only [Fintype.card_fin,Search.limit] using
    Compute.work_bound (V := Fin n) (by simpa using hn) K

end A57
end
