import A57.Construction
import A57.Distance
import A57.Consequences
import math.MixingExecute
import math.MixingFour

/-!
# Both targets of A57, with the actual continuous-time walk

The limit theorem does not assume convergence. Codes are formed from a
finite integer table and a bit word using rational rules. Equivalence of
codes refers only to the two spaces, completed coordinates and free bits.
-/

set_option autoImplicit false
noncomputable section
namespace A57
open SpectralMixing Filter Topology
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem continuous_time_limit (u v : V) :
    Tendsto (fun T : ℝ => T⁻¹ * ∫ t in 0..T,
      Complex.normSq (NormedSpace.exp (((t : ℂ) * Complex.I) • G.adjMatrix ℂ) u v))
      atTop (𝓝 (averageMixing G u v)) :=
  meanWalk_tendsto G u v

/-- No assumptions on the order, spectrum, degrees or number of vertex classes. -/
theorem classification :
    (∃ x : Layers.Code V, x.graph = G) ↔
      G.Connected ∧ (Matrix.of fun u v => limUnder atTop (fun T : ℝ => T⁻¹ * ∫ t in 0..T,
        Complex.normSq (NormedSpace.exp (((t : ℂ) * Complex.I) • G.adjMatrix ℂ) u v))).rank = 2 := by
  change _ ↔ G.Connected ∧ (timeAverage G).rank = 2
  rw [timeAverage_eq,Layers.Code.generates]

/-- The integer data have n independent generators, and every admissible
pair of marks extends to a valid set of n coordinates. -/
theorem coordinates {S : Layers.Space V} (h : Layers.Full S) (hs : S ∈ Layers.spaces V)
    {a b : V} (hl : Layers.Loops S a b) :
    (∃ B : V → Matrix V V ℝ, LinearIndependent ℝ B ∧
      (∀ i, B i ∈ Layers.palette V) ∧ Submodule.span ℝ (Set.range B) = S) ∧
    ∃ T : Layers.Table V, T.Valid ∧ T.S = S ∧ T.a = a ∧ T.b = b :=
  ⟨h.bounded_basis hs,h.coordinates hl hs⟩

/-- An equivalent construction by linear systems on integer layers.
No choice of common eigenbasis occurs in the input, the tests or the output. -/
theorem pencil_classification :
    (∃ (T : Layers.Table V) (h : T.Valid) (w : T.Bits), T.Covers ∧
        (∀ u v, h.complete w u v = 0 ∨ h.complete w u v = 1) ∧
        Function.Injective (h.pencil (T.bits w)) ∧ h.graph w = G) ↔
      G.Connected ∧ (timeAverage G).rank = 2 := by
  rw [timeAverage_eq,← Layers.Code.generates]
  constructor
  · rintro ⟨T,h,w,hc,hb,hi,hg⟩
    refine ⟨⟨T,h,hc,w,(h.accept_iff w).mpr ⟨hb,hi⟩⟩,?_⟩
    exact (h.draw_eq w).trans hg
  · rintro ⟨x,hx⟩
    have ht := (x.valid.accept_iff x.word).mp x.accepted
    exact ⟨x.table,x.valid,x.word,x.covered,ht.1,ht.2,
      (x.valid.draw_eq x.word).symm.trans hx⟩

/-- Each nonempty family has a common physical time-average matrix.
The tables and the free positions need not be the same. -/
theorem same_family (x y : Layers.Code V) (h : x.table.S = y.table.S) :
    Commute (x.graph.adjMatrix ℝ) (y.graph.adjMatrix ℝ) ∧
    timeAverage x.graph = timeAverage y.graph := by
  have hy := y.mem
  rw [← x.valid.same_outputs y.valid h] at hy
  rw [timeAverage_eq,timeAverage_eq]
  exact ⟨x.valid.commute x.mem hy,x.valid.same_mixing x.mem hy⟩

/-- Comparing two codes uses just transport of the space and the free bits. -/
theorem codes_iso (x y : Layers.Code V) :
    (∃ e : Equiv.Perm V, x.Carries y e) ↔ Nonempty (x.graph ≃g y.graph) :=
  x.equivalent_iff y

/-- The induced map from codes modulo transport to connected graphs of
time-average rank two modulo graph isomorphism is a bijection. -/
theorem unlabelled_classification (W : Type*) [Fintype W] [DecidableEq W] :
    Function.Bijective (Layers.realize W) :=
  Layers.realize_bijective W

/-- Primitive distance-regular graphs with the two-vertex exception. -/
theorem primitive_time_rank (hr : DistanceRegular G) (hp : Primitive G) :
    (Matrix.of fun u v => limUnder atTop (fun T : ℝ => T⁻¹ * ∫ t in 0..T,
      Complex.normSq (NormedSpace.exp (((t : ℂ) * Complex.I) • G.adjMatrix ℂ) u v))).rank =
      if Fintype.card V = 2 then 1 else Fintype.card V := by
  change (timeAverage G).rank = _
  rw [timeAverage_eq,primitive_rank G hr hp]

/-- A finite enumeration by bounded digits, rational arithmetic and bits.
The left side has no graph property built into the enumeration. -/
theorem exact_classification :
    G.adjMatrix ℚ ∈ Layers.Exact.enumerate V ↔
      G.Connected ∧ (Matrix.of fun u v => limUnder atTop (fun T : ℝ => T⁻¹ * ∫ t in 0..T,
        Complex.normSq (NormedSpace.exp (((t : ℂ) * Complex.I) • G.adjMatrix ℂ) u v))).rank = 2 := by
  rw [Layers.Exact.mem_enumerate]
  exact Layers.Exact.Recipe.generates G

/-- No extraneous matrices occur. Every returned matrix is an adjacency
matrix, and every connected graph of rank two is represented. -/
theorem exact_outputs (M : Matrix V V ℚ) :
    M ∈ Layers.Exact.enumerate V ↔
      ∃ H : SimpleGraph V, M = H.adjMatrix ℚ ∧ H.Connected ∧ (timeAverage H).rank = 2 := by
  constructor
  · intro hm
    obtain ⟨x,he⟩ := (Layers.Exact.Recipe.outputs M).mp ((Layers.Exact.mem_enumerate M).mp hm)
    refine ⟨x.graph,Layers.Exact.lift_injective ?_,x.correct_time⟩
    rw [he,x.matrix_eq]
    ext u v
    by_cases h : x.graph.Adj u v <;> simp [Layers.Exact.liftMatrix,SimpleGraph.adjMatrix_apply,h]
  · rintro ⟨H,rfl,hc,hr⟩
    exact (exact_classification H).mpr ⟨hc,hr⟩

/-- Entrywise convergence and the rank can be read without a chosen limit. -/
theorem walk_rank_iff (r : ℕ) :
    (timeAverage G).rank = r ↔
      ∃! M : Matrix V V ℝ, (∀ u v, Tendsto (fun T : ℝ =>
        (∫ t in 0..T, ‖NormedSpace.exp (((t : ℂ) * Complex.I) • G.adjMatrix ℂ) u v‖ ^ 2) / T)
        atTop (𝓝 (M u v))) ∧ M.rank = r := by
  rw [timeAverage_eq]
  have hl (u v : V) : Tendsto (fun T : ℝ =>
      (∫ t in 0..T, ‖NormedSpace.exp (((t : ℂ) * Complex.I) • G.adjMatrix ℂ) u v‖ ^ 2) / T)
      atTop (𝓝 (averageMixing G u v)) := by
    simpa only [Complex.normSq_eq_norm_sq, div_eq_inv_mul] using continuous_time_limit G u v
  constructor
  · intro h
    refine ⟨averageMixing G, ⟨hl,h⟩, ?_⟩
    rintro M ⟨hm,_⟩
    ext u v
    exact tendsto_nhds_unique (hm u v) (hl u v)
  · rintro ⟨M,⟨hm,hr⟩,_⟩
    have he : averageMixing G = M := by
      ext u v
      exact tendsto_nhds_unique (hl u v) (hm u v)
    exact he.symm ▸ hr

/-- Arbitrary rational input. The right side uses only a simple graph,
connectivity, the usual squared norm, an integral, convergence and rank. -/
theorem enumeration_walk (A : Matrix V V ℚ) :
    A ∈ Layers.Exact.enumerate V ↔
      ∃ H : SimpleGraph V, A = H.adjMatrix ℚ ∧ H.Connected ∧
        ∃! M : Matrix V V ℝ, (∀ u v, Tendsto (fun T : ℝ =>
          (∫ t in 0..T, ‖NormedSpace.exp (((t : ℂ) * Complex.I) • H.adjMatrix ℂ) u v‖ ^ 2) / T)
          atTop (𝓝 (M u v))) ∧ M.rank = 2 := by
  simp only [exact_outputs, walk_rank_iff]

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- The distance-regular hypothesis expressed by equality of actual counts. -/
theorem counted_intersections
    (hc : G.Connected)
    (hi : ∀ x y x' y', G.dist x y = G.dist x' y' → ∀ i j : ℕ,
      (Finset.univ.filter (fun z => G.dist x z = i ∧ G.dist y z = j)).card =
      (Finset.univ.filter (fun z => G.dist x' z = i ∧ G.dist y' z = j)).card) :
    DistanceRegular G := by
  let count (x y : V) (i j : ℕ) :=
    (Finset.univ.filter (fun z => G.dist x z = i ∧ G.dist y z = j)).card
  let attainable (r : ℕ) := ∃ p : V × V, G.dist p.1 p.2 = r
  let value (i j r : ℕ) : ℝ :=
    if h : attainable r then count h.choose.1 h.choose.2 i j else 0
  refine ⟨hc,value,?_⟩
  intro x y i j
  have h : attainable (G.dist x y) := ⟨(x,y),rfl⟩
  have ce : count x y i j = count h.choose.1 h.choose.2 i j :=
    hi _ _ _ _ h.choose_spec.symm i j
  unfold value
  rw [dif_pos h,← ce]
  unfold count
  rw [← Finset.sum_boole]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hx : G.dist x z = i <;> by_cases hy : G.dist y z = j <;>
    simp [Radial.shell,hx,hy]

/-- The primitive conclusion using cardinalities of intersections,
connectivity of the distance relations and the literal quantum walk. -/
theorem primitive_walk
    (hc : G.Connected)
    (hi : ∀ x y x' y', G.dist x y = G.dist x' y' → ∀ i j : ℕ,
      (Finset.univ.filter (fun z => G.dist x z = i ∧ G.dist y z = j)).card =
      (Finset.univ.filter (fun z => G.dist x' z = i ∧ G.dist y' z = j)).card)
    (hp : ∀ r, 0 < r → r ≤ G.diam →
      (SimpleGraph.fromRel (fun x y => G.dist x y = r)).Connected) :
    ∃! M : Matrix V V ℝ, (∀ u v, Tendsto (fun T : ℝ =>
      (∫ t in 0..T, ‖NormedSpace.exp (((t : ℂ) * Complex.I) • G.adjMatrix ℂ) u v‖ ^ 2) / T)
      atTop (𝓝 (M u v))) ∧ M.rank = if Fintype.card V = 2 then 1 else Fintype.card V := by
  apply (walk_rank_iff G _).mp
  apply primitive_time_rank G (counted_intersections G hc hi)
  intro r hr hd
  have he : distanceGraph G r = SimpleGraph.fromRel (fun x y => G.dist x y = r) := by
    apply SimpleGraph.ext
    funext x y
    apply propext
    rw [SimpleGraph.fromRel_adj,show G.dist y x = G.dist x y from G.dist_comm,or_self]
    rfl
  rw [he]
  exact hp r hr hd

end A57
end
