import math.MixingAlphabet

/-!
# Signed vertex patterns

A pattern consists of two marked vertices, a height at each vertex, two
weights for each column, and signs. Each choice comes from a finite set
fixed before any edges are selected. A valid pattern gives a family of
symmetric matrices. Ties between multipliers are allowed exactly for
columns with disjoint supports.
-/

set_option autoImplicit false
noncomputable section
namespace SpectralMixing
open Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}

/-- All entries are chosen from explicit finite alphabets. -/
structure Pattern (V : Type*) [Fintype V] [DecidableEq V] where
  a : V
  b : V
  level : V → ↥(Alphabet.levels V)
  left : V → ↥(Alphabet.weights V)
  right : V → ↥(Alphabet.weights V)
  neg : V → V → Bool

instance : Fintype (Pattern V) :=
  Fintype.ofInjective (fun P : Pattern V =>
    ((P.a, P.b), (P.level, P.neg), (P.left, P.right))) (by
      intro P R
      cases P
      cases R
      simp
      exact fun ha hb ht hn hl hr => ⟨ha,hb,ht,hl,hr,hn⟩)

namespace Pattern
variable (P : Pattern V)

def height (u : V) : ℝ := P.level u

def weight (u i : V) : ℝ :=
  (1 - P.height u) * (P.left i : ℝ) + P.height u * (P.right i : ℝ)

/-- Each column signs the same interpolation of its two endpoint weights. -/
def frame : Matrix V V ℝ :=
  .of fun u i => if P.neg u i then -Real.sqrt (P.weight u i) else Real.sqrt (P.weight u i)

structure Valid : Prop where
  at_a : P.height P.a = 0
  at_b : P.height P.b = 1
  range : ∀ u, 0 ≤ P.height u ∧ P.height u ≤ 1
  varies : ∃ i, (P.left i : ℝ) ≠ (P.right i : ℝ)
  nonneg : ∀ u i, 0 ≤ P.weight u i
  orthogonal : P.frameᵀ * P.frame = 1

/-- Forbid ties on any two columns sharing a nonzero position. -/
def Allowed (z : V → ℝ) : Prop :=
  ∀ i j, i ≠ j → z i = z j → ∀ u, P.frame u i * P.frame u j = 0

/-- The label on a pair is fixed by the pattern alone. -/
def label (e : V × V) (i : V) : ℝ := P.frame e.1 i * P.frame e.2 i

def matrix (z : V → ℝ) : Matrix V V ℝ :=
  P.frame * diagonal z * P.frameᵀ

theorem entry (z : V → ℝ) (u v : V) :
    P.matrix z u v = P.label (u,v) ⬝ᵥ z := by
  rw [matrix, Matrix.mul_apply, dotProduct]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_diagonal, transpose_apply]
  simp only [label]
  ring

variable {P}

theorem Valid.square (h : P.Valid) (u i : V) : (P.frame u i)^2 = P.weight u i := by
  unfold frame
  rw [of_apply]
  split <;> simp only [neg_sq, Real.sq_sqrt (h.nonneg u i)]

theorem Valid.left (h : P.Valid) (i : V) : (P.frame P.a i)^2 = (P.left i : ℝ) := by
  simp [h.square, weight, h.at_a]

theorem Valid.right (h : P.Valid) (i : V) : (P.frame P.b i)^2 = (P.right i : ℝ) := by
  simp [h.square, weight, h.at_b]

theorem Valid.affine (h : P.Valid) (u i : V) :
    (P.frame u i)^2 = (1 - P.height u) * (P.frame P.a i)^2 + P.height u * (P.frame P.b i)^2 := by
  rw [h.left, h.right]
  exact h.square u i

theorem Valid.rows (h : P.Valid) : P.frame * P.frameᵀ = 1 :=
  mul_eq_one_comm.mp h.orthogonal

theorem Valid.diff (h : P.Valid) : ∃ i, (P.frame P.a i)^2 ≠ (P.frame P.b i)^2 := by
  obtain ⟨i,hi⟩ := h.varies
  exact ⟨i, by rw [h.left,h.right]; exact hi⟩

theorem Valid.distinct (h : P.Valid) : P.a ≠ P.b := by
  intro e
  have ht := h.at_a
  rw [e,h.at_b] at ht
  exact one_ne_zero ht

theorem Valid.cover (h : P.Valid) (i : V) : P.frame P.a i ≠ 0 ∨ P.frame P.b i ≠ 0 := by
  by_contra! hh
  have hz (u : V) : P.frame u i * P.frame u i = 0 := by
    rw [← sq,h.affine,hh.1,hh.2]
    ring
  have he := congrArg (fun M : Matrix V V ℝ => M i i) h.orthogonal
  simp [Matrix.mul_apply, hz] at he

/-- Any interior vertex sees every column. -/
theorem Valid.interior (h : P.Valid) (u : V) (hu : 0 < P.height u) (hv : P.height u < 1)
    (i : V) : P.frame u i ≠ 0 := by
  have he : 0 < P.frame u i ^ 2 := by
    rw [h.affine]
    rcases h.cover i with hi|hi
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hv) (sq_pos_of_ne_zero hi))
        (mul_nonneg hu.le (sq_nonneg _))
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_pos.mpr hv).le (sq_nonneg _))
        (mul_pos hu (sq_pos_of_ne_zero hi))
  exact fun h0 => by simp [h0] at he

/-- A genuine interior level rules out every collision. -/
theorem Valid.no_ties (h : P.Valid) (u : V) (hu : 0 < P.height u) (hv : P.height u < 1)
    {z : V → ℝ} (hz : P.Allowed z) : Function.Injective z := by
  intro i j he
  by_contra hij
  exact mul_ne_zero (h.interior u hu hv i) (h.interior u hu hv j) (hz i j hij he u)

end Pattern

namespace Modes
variable (D : Modes A)

/-- The off-diagonal coordinates of a split feature vanish identically. -/
theorem Split.off {D : Modes A} (h : D.Split) (u i j : V) (hij : i ≠ j) :
    D.feature u (i,j) = 0 := by
  by_cases he : D.energy i = D.energy j
  · simp [feature, he, h i j hij he u]
  · simp [feature, he]

theorem diag_entry (u i : V) : D.feature u (i,i) = (D.Q u i)^2 := by
  simp [feature, sq]

theorem Split.row_eq {D : Modes A} (h : D.Split) (u v : V) :
    D.feature.row u = D.feature.row v ↔ ∀ i, (D.Q u i)^2 = (D.Q v i)^2 := by
  constructor
  · intro e i
    rw [← D.diag_entry, ← D.diag_entry]
    exact congrFun e (i,i)
  · intro e
    funext ⟨i,j⟩
    change D.feature u (i,j) = D.feature v (i,j)
    by_cases hij : i = j
    · rw [hij,D.diag_entry,D.diag_entry,e]
    · rw [h.off _ _ _ hij,h.off _ _ _ hij]

/-- In a split basis, two endpoint profiles and one height per vertex suffice. -/
theorem rank_from_pattern [Nonempty V] {P : Pattern V} (h : P.Valid)
    (hq : D.Q = P.frame) (hz : P.Allowed D.energy) : D.mixing.rank = 2 := by
  have hs : D.Split := by simpa only [Split,hq,Pattern.Allowed] using hz
  refine D.mixing_line.mpr ⟨P.a,P.b,?_,?_⟩
  · obtain ⟨i,hi⟩ := h.diff
    intro e
    apply hi
    rw [← hq]
    exact (hs.row_eq _ _).mp e i
  · intro u
    refine ⟨P.height u, ?_⟩
    rintro ⟨i,j⟩
    simp only [Matrix.row]
    by_cases hij : i = j
    · rw [hij,diag_entry,diag_entry,diag_entry,hq]
      exact h.affine _ _
    · rw [hs.off _ _ _ hij,hs.off _ _ _ hij,hs.off _ _ _ hij]
      ring

/-- Normalize by the minimum and maximum of a varying squared column. -/
theorem endpoints [Nonempty V] (h : D.Split) (hr : D.mixing.rank = 2) :
    ∃ a b k, (D.Q a k)^2 < (D.Q b k)^2 ∧
    ∀ u, (D.Q a k)^2 ≤ (D.Q u k)^2 ∧ (D.Q u k)^2 ≤ (D.Q b k)^2 ∧
      ∀ i, (D.Q u i)^2 =
        (1 - ((D.Q u k)^2 - (D.Q a k)^2) / ((D.Q b k)^2 - (D.Q a k)^2)) * (D.Q a i)^2 +
        ((D.Q u k)^2 - (D.Q a k)^2) / ((D.Q b k)^2 - (D.Q a k)^2) * (D.Q b i)^2 := by
  obtain ⟨x,y,hxy,_⟩ := D.mixing_line.mp hr
  rw [Ne, h.row_eq] at hxy
  push Not at hxy
  obtain ⟨k,hk⟩ := hxy
  let f := fun u => (D.Q u k)^2
  obtain ⟨a,_,ha⟩ := exists_min_image univ f univ_nonempty
  obtain ⟨b,_,hb⟩ := exists_max_image univ f univ_nonempty
  have lt : f a < f b := by
    rcases lt_or_gt_of_ne hk with e|e
    · exact lt_of_le_of_lt (ha x (mem_univ _)) (lt_of_lt_of_le e (hb y (mem_univ _)))
    · exact lt_of_le_of_lt (ha y (mem_univ _)) (lt_of_lt_of_le e (hb x (mem_univ _)))
  have hab : D.feature.row a ≠ D.feature.row b := fun e => lt.ne ((h.row_eq a b).mp e k)
  refine ⟨a,b,k,lt,fun u => ⟨ha u (mem_univ _), hb u (mem_univ _), ?_⟩⟩
  obtain ⟨t,ht⟩ := line_through D.feature (mass V) D.mass_one
    (D.mixing_rank.symm.trans hr : D.feature.rank = 2) hab u
  have e (i : V) : (D.Q u i)^2 = (1-t) * (D.Q a i)^2 + t * (D.Q b i)^2 := by
    simpa only [diag_entry] using ht (i,i)
  have ratio : (f u - f a) / (f b - f a) = t := by
    apply (div_eq_iff (sub_pos.mpr lt).ne').mpr
    unfold f
    linear_combination e k
  intro i
  dsimp only [f] at ratio
  rw [ratio]
  exact e i

end Modes

theorem pattern_exists [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hr : (averageMixing G).rank = 2) :
    ∃ (P : Pattern V) (z : V → ℝ), P.Valid ∧ P.Allowed z ∧ P.matrix z = G.adjMatrix ℝ := by
  obtain ⟨D,hs,hD⟩ := (modes (adjacency_hermitian G)).exists_split hr
  obtain ⟨a,b,k,lt,h⟩ := D.endpoints hs hD
  let f := fun u => (D.Q u k)^2
  let t := fun u => (f u - f a) / (f b - f a)
  have hd : 0 < f b - f a := sub_pos.mpr lt
  have hw := Alphabet.square_mem G D hs
  let P : Pattern V := {
    a := a
    b := b
    level := fun u => ⟨t u, Alphabet.level_mem (hw a k) (hw b k) (hw u k)⟩
    left := fun i => ⟨_,hw a i⟩
    right := fun i => ⟨_,hw b i⟩
    neg := fun u i => decide (D.Q u i < 0) }
  have hsq (u i : V) : P.weight u i = (D.Q u i)^2 := (h u).2.2 i |>.symm
  have hq : P.frame = D.Q := by
    ext u i
    rw [Pattern.frame,of_apply,hsq,Real.sqrt_sq_eq_abs]
    change (if decide (D.Q u i < 0) then -|D.Q u i| else |D.Q u i|) = _
    by_cases e : D.Q u i < 0
    · simp [e,abs_of_neg e]
    · simp [e,abs_of_nonneg (not_lt.mp e)]
  refine ⟨P,D.energy,⟨?_,?_,?_,⟨k,lt.ne⟩,?_,?_⟩,?_,?_⟩
  · change t a = 0
    simp [t]
  · change t b = 1
    exact div_self hd.ne'
  · intro u
    exact ⟨div_nonneg (sub_nonneg.mpr (h u).1) hd.le,
      (div_le_one hd).mpr (sub_le_sub_right (h u).2.1 _)⟩
  · intro u i
    rw [hsq]
    exact sq_nonneg _
  · rw [hq]
    exact D.cols
  · rw [Pattern.Allowed,hq]
    exact hs
  · rw [Pattern.matrix,hq]
    exact D.decomp.symm

theorem pattern_rank [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {P : Pattern V} {z : V → ℝ} (h : P.Valid) (hz : P.Allowed z)
    (he : P.matrix z = G.adjMatrix ℝ) : (averageMixing G).rank = 2 := by
  let D : Modes (G.adjMatrix ℝ) := ⟨z,P.frame,h.orthogonal,h.rows,he.symm⟩
  rw [averageMixing, Modes.mixing_independent _ D]
  exact D.rank_from_pattern h rfl hz

end SpectralMixing
end
