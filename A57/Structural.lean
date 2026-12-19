import A57.UnitLattice
import A57.Statement

/-!
# Which orthogonal frames occur?

The left side of 'occurrence' uses the marked lattice, shortest vectors in
its parity classes, their orthogonality graph and the collision polynomial.
It requests no graph. The right side refers to an actual connected graph,
the physical time average and a split spectral decomposition in the
specified frame. The final theorems also identify every individual output.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Order
open Matrix Finset SpectralMixing SpectralMixing.Layers
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (Q : Matrix V V ℝ)

structure Shape : Prop where
  positive : ∃ i, ∀ u v, 0 < Q u i * Q v i
  line : ∃ a b, Loops (space Q) a b

def collision (z : V → ℝ) : ℝ :=
  ∏ i, ∏ j, if i ≠ j ∧ ∃ u, Q u i * Q u j ≠ 0 then (z i - z j)^2 else 1

theorem collision_iff (z : V → ℝ) :
    collision Q z ≠ 0 ↔ ∀ i j, i ≠ j → z i = z j → ∀ u, Q u i * Q u j = 0 := by
  simp only [collision, prod_ne_zero_iff, mem_univ, forall_const]
  constructor
  · intro h i j hne he u
    by_contra hp
    have hc : i ≠ j ∧ ∃ u, Q u i * Q u j ≠ 0 := ⟨hne,u,hp⟩
    have bad := h i j
    rw [if_pos hc,he] at bad
    simp at bad
  · intro h i j
    split
    · rename_i hc
      obtain ⟨hne,u,hu⟩ := hc
      exact pow_ne_zero 2 (sub_ne_zero.mpr (fun he => hu (h _ _ hne he u)))
    · exact one_ne_zero

variable {Q}

def Selects (hq : Qᵀ * Q = 1) (z : V → ℝ) : Prop :=
  Shape Q ∧ (geometry hq).Built z ∧ collision Q z ≠ 0

/-- The exact condition on a supplied frame, before reading any adjacencies. -/
def Certificate (hq : Qᵀ * Q = 1) : Prop :=
  Shape Q ∧ ∃ s : Finset (V → ℝ), (geometry hq).Clique s ∧
    collision Q (∑ x ∈ s, x) ≠ 0

/-- The graph is read out only from the selected sum. -/
def draw {hq : Qᵀ * Q = 1} {z : V → ℝ} (h : Selects hq z) : SimpleGraph V where
  Adj u v := form Q z u v = 1
  symm := by
    constructor
    intro u v he
    exact ((full_space hq).symmetric _ ⟨z,rfl⟩).apply u v |>.trans he
  loopless := by
    constructor
    intro u
    rw [((clique_iff hq z).mp h.2.1).1]
    exact zero_ne_one

variable {hq : Qᵀ * Q = 1} {z : V → ℝ}

theorem matrix_draw (h : Selects hq z) [DecidableRel (draw h).Adj] :
    form Q z = (draw h).adjMatrix ℝ := by
  ext u v
  rw [SimpleGraph.adjMatrix_apply]
  split
  · exact ‹(draw h).Adj u v›
  · exact (((clique_iff hq z).mp h.2.1).2 u v).resolve_right ‹¬(draw h).Adj u v›

private theorem shape_of_graph {G : SimpleGraph V} [DecidableRel G.Adj]
    (D : Modes (G.adjMatrix ℝ)) (hs : D.Split) (hc : G.Connected)
    (hr : (timeAverage G).rank = 2) : Shape D.Q := by
  let _ := hc.nonempty
  rw [timeAverage_eq,averageMixing,Modes.mixing_independent _ D] at hr
  obtain ⟨a,b,k,hk,he⟩ := D.endpoints hs hr
  refine ⟨D.connected_column hc, a,b, ⟨form D.Q (Pi.single k 1),⟨_,rfl⟩,?_⟩,?_⟩
  · simpa only [atom,sq] using hk.ne
  · intro u
    let t := ((D.Q u k)^2 - (D.Q a k)^2) / ((D.Q b k)^2 - (D.Q a k)^2)
    refine ⟨t,?_⟩
    rintro _ ⟨w,rfl⟩
    rw [entry,entry,entry,Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have eq : D.Q u i ^ 2 = (1-t) * D.Q a i ^ 2 + t * D.Q b i ^ 2 := (he u).2.2 i
    linear_combination w i * eq

private theorem connected {G : SimpleGraph V} [DecidableRel G.Adj]
    (D : Modes (G.adjMatrix ℝ)) (hs : D.Split) (h : Shape D.Q) : G.Connected := by
  obtain ⟨a,b,_⟩ := h.line
  let _ : Nonempty V := ⟨a⟩
  obtain ⟨i,hi⟩ := h.positive
  have loc := (local_iff D).mpr hs
  refine ⟨fun u v => ?_⟩
  obtain ⟨c,hc⟩ := loc v (form D.Q (Pi.single i 1)) ⟨_,rfl⟩
  by_contra hn
  apply (hi u v).ne'
  rw [← atom,← hc,combine,Matrix.sum_apply]
  refine sum_eq_zero fun k _ => ?_
  have : IsEmpty {p : G.Walk u v | p.length = k} := ⟨fun p => hn ⟨p.val⟩⟩
  simp [count_walks]

theorem realizes {G : SimpleGraph V} [DecidableRel G.Adj] (h : Selects hq z)
    (he : form Q z = G.adjMatrix ℝ) :
    G.Connected ∧ (timeAverage G).rank = 2 ∧
      ∃ D : Modes (G.adjMatrix ℝ), D.Split ∧ D.Q = Q ∧ D.energy = z := by
  let D : Modes (G.adjMatrix ℝ) := ⟨z,Q,hq,mul_eq_one_comm.mp hq,he.symm⟩
  have hs : D.Split := (collision_iff Q z).mp h.2.2
  have hc := connected D hs h.1
  let _ := hc.nonempty
  obtain ⟨a,b,hl⟩ := h.1.line
  refine ⟨hc,?_,D,hs,rfl,rfl⟩
  rw [timeAverage_eq,averageMixing,Modes.mixing_independent _ D]
  exact rank_of_loops D hl ((local_iff D).mpr hs)

theorem selects_of_split {G : SimpleGraph V} [DecidableRel G.Adj]
    (D : Modes (G.adjMatrix ℝ)) (hs : D.Split) (hc : G.Connected)
    (hr : (timeAverage G).rank = 2) : Selects D.cols D.energy := by
  refine ⟨shape_of_graph D hs hc hr,(clique_iff D.cols _).mpr ?_,
    (collision_iff D.Q _).mpr hs⟩
  rw [show form D.Q D.energy = G.adjMatrix ℝ from D.decomp.symm]
  constructor
  · intro u
    simp [SimpleGraph.adjMatrix_apply]
  · intro u v
    by_cases h : G.Adj u v <;> simp [SimpleGraph.adjMatrix_apply,h]

/-- Fixed-frame productivity. No integrality or rationality hypothesis on Q. -/
theorem occurrence (Q : Matrix V V ℝ) (hq : Qᵀ * Q = 1) :
    Certificate hq ↔
      ∃ (G : SimpleGraph V) (D : Modes (G.adjMatrix ℝ)),
        G.Connected ∧ (timeAverage G).rank = 2 ∧ D.Split ∧ D.Q = Q := by
  constructor
  · rintro ⟨h,s,hc,he⟩
    have sel : Selects hq (∑ x ∈ s, x) := ⟨h,⟨s,hc,rfl⟩,he⟩
    obtain ⟨hg,hr,D,hs,heq,_⟩ := realizes sel (matrix_draw sel)
    exact ⟨draw sel,D,hg,hr,hs,heq⟩
  · rintro ⟨G,D,hg,hr,hs,rfl⟩
    obtain ⟨shape,⟨s,hc,he⟩,ok⟩ := selects_of_split D hs hg hr
    exact ⟨shape,s,hc,by rw [he]; exact ok⟩

/-- The marked lattice really has a rational algebra in every positive case. -/
theorem bounded_basis (h : Certificate hq) : integralPart (space Q) = space Q := by
  obtain ⟨G,D,hc,hr,hs,rfl⟩ := (occurrence Q hq).mp h
  let _ := hc.nonempty
  rw [timeAverage_eq,averageMixing,Modes.mixing_independent _ D] at hr
  exact integer_span G D hs hr

theorem classification (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∃ (Q : Matrix V V ℝ) (hq : Qᵀ * Q = 1) (z : V → ℝ),
      Selects hq z ∧ form Q z = G.adjMatrix ℝ) ↔
      G.Connected ∧ (timeAverage G).rank = 2 := by
  constructor
  · rintro ⟨_,_,_,h,he⟩
    exact ⟨(realizes h he).1,(realizes h he).2.1⟩
  · rintro ⟨hc,hr⟩
    let _ := hc.nonempty
    have h := hr
    rw [timeAverage_eq] at h
    obtain ⟨D,hs,_⟩ := (modes (adjacency_hermitian G)).exists_split h
    exact ⟨D.Q,D.cols,D.energy,selects_of_split D hs hc hr,D.decomp.symm⟩

theorem outputs (M : Matrix V V ℝ) :
    (∃ (Q : Matrix V V ℝ) (hq : Qᵀ * Q = 1) (z : V → ℝ),
      Selects hq z ∧ form Q z = M) ↔
      ∃ G : SimpleGraph V, G.adjMatrix ℝ = M ∧ G.Connected ∧ (timeAverage G).rank = 2 := by
  constructor
  · rintro ⟨Q,hq,z,h,rfl⟩
    have ok := realizes h (matrix_draw h)
    exact ⟨draw h,(matrix_draw h).symm,ok.1,ok.2.1⟩
  · rintro ⟨G,rfl,hg,hr⟩
    exact (classification G).mpr ⟨hg,hr⟩

end A57.Order
end
