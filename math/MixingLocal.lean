import math.MixingLayers

/-!
# Local span and loop conditions

The allowed collisions have an equivalent formulation using only the
column spaces of small matrices. The entries in these tests are polynomials
in the edge bits of a table. This removes the eigenbasis from the input.
-/

set_option autoImplicit false
noncomputable section
namespace SpectralMixing.Layers
open Matrix Module Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}

/-- The first n powers with arbitrary coefficients. -/
def combine (A : Matrix V V ℝ) (c : ℕ → ℝ) : Matrix V V ℝ :=
  ∑ k ∈ range (Fintype.card V), c k • A ^ k

/-- At each vertex the columns supplied by the layers must be obtainable
from the first n powers. Different vertices may use different coefficients. -/
def Local (S : Space V) (A : Matrix V V ℝ) : Prop :=
  ∀ u, ∀ B ∈ S, ∃ c : ℕ → ℝ, ∀ v, combine A c v u = B v u

/-- The vectors of loop weights lie on one nonconstant affine line. -/
def Loops (S : Space V) (a b : V) : Prop :=
  (∃ B ∈ S, B a a ≠ B b b) ∧
  ∀ u, ∃ t : ℝ, ∀ B ∈ S, B u u = (1-t) * B a a + t * B b b

variable (D : Modes A)

theorem combine_eq (c : ℕ → ℝ) :
    combine A c = form D.Q (fun i => ∑ k ∈ range (Fintype.card V), c k * D.energy i ^ k) := by
  ext u v
  rw [combine, Matrix.sum_apply,entry]
  simp only [Matrix.smul_apply, smul_eq_mul,D.power_entry,Finset.mul_sum,Finset.sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem col_iff (u : V) (x y : V → ℝ) :
    (∀ v, form D.Q x v u = form D.Q y v u) ↔
    ∀ i, D.Q u i ≠ 0 → x i = y i := by
  constructor
  · intro he i hi
    have h (z : V → ℝ) : (D.Qᵀ * form D.Q z) i u = z i * D.Q u i := by
      change (D.Qᵀ * (D.Q * diagonal z * D.Qᵀ)) i u = _
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,D.cols,one_mul,Matrix.diagonal_mul,transpose_apply]
    exact mul_right_cancel₀ hi (by rw [← h,← h,Matrix.mul_apply,Matrix.mul_apply]; simp_rw [he])
  · intro h v
    rw [entry,entry]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : D.Q u i = 0
    · simp [hi]
    · rw [h i hi]

/-- The nonspectral local test and disjoint support in tied eigenspaces
are equivalent, for any real symmetric matrix in the family. -/
theorem local_iff [Nonempty V] : Local (space D.Q) A ↔ D.Split := by
  classical
  constructor
  · intro h i j hij he u
    by_contra hn
    obtain ⟨hi,hj⟩ := mul_ne_zero_iff.mp hn
    obtain ⟨c,hc⟩ := h u _ (show form D.Q (Pi.single i 1) ∈ space D.Q from ⟨_,rfl⟩)
    rw [combine_eq D, col_iff] at hc
    have a := hc i hi
    have b := hc j hj
    rw [he, b] at a
    simp [Ne.symm hij] at a
  · rintro hs u _ ⟨z,rfl⟩
    let seen := fun r => ∃ i, D.energy i = r ∧ D.Q u i ≠ 0
    let f := fun r => if h : seen r then z h.choose else 0
    obtain ⟨c,hc⟩ := D.realize f
    refine ⟨c,?_⟩
    rw [combine_eq D, col_iff]
    intro i hi
    have h : seen (D.energy i) := ⟨i,rfl,hi⟩
    have eq : h.choose = i := by
      by_contra hne
      exact mul_ne_zero h.choose_spec.2 hi (hs _ i hne h.choose_spec.1 u)
    rw [hc,show f _ = _ from dif_pos h,eq]

theorem loops_of_pattern {P : Pattern V} (h : P.Valid) : Loops (space P.frame) P.a P.b := by
  obtain ⟨i,hi⟩ := h.diff
  refine ⟨⟨form P.frame (Pi.single i 1),⟨_,rfl⟩,?_⟩,?_⟩
  · simpa only [atom,sq] using hi
  · rintro u
    refine ⟨P.height u,?_⟩
    rintro _ ⟨z,rfl⟩
    change P.matrix z u u = (1-P.height u)*P.matrix z P.a P.a + P.height u*P.matrix z P.b P.b
    rw [Pattern.entry,Pattern.entry,Pattern.entry,h.diag_affine,add_dotProduct,
      smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul]

theorem rank_of_loops [Nonempty V] {a b : V} (h : Loops (space D.Q) a b)
    (hl : Local (space D.Q) A) : D.mixing.rank = 2 := by
  have hs := (local_iff D).mp hl
  obtain ⟨⟨_,⟨z,rfl⟩,hz⟩,ht⟩ := h
  refine D.mixing_line.mpr ⟨a,b,?_,?_⟩
  · intro he
    apply hz
    rw [entry,entry]
    refine sum_congr rfl fun i _ => ?_
    have eq := (hs.row_eq _ _).mp he i
    linear_combination z i * eq
  · intro u
    obtain ⟨t,ht⟩ := ht u
    refine ⟨t,?_⟩
    rintro ⟨i,j⟩
    simp only [Matrix.row,hs.feature_eq]
    split
    · simpa only [atom,sq] using ht _ (show form D.Q (Pi.single i 1) ∈ space D.Q from ⟨_,rfl⟩)
    · ring

theorem sound [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {a b : V} {S : Space V}
    (h : Full S) (hv : Loops S a b) (hg : G.adjMatrix ℝ ∈ S)
    (hl : Local S (G.adjMatrix ℝ)) : (averageMixing G).rank = 2 := by
  obtain ⟨Q,hq,rfl⟩ := h.frame
  obtain ⟨z,hz⟩ := hg
  let F : Modes (G.adjMatrix ℝ) := ⟨z,Q,hq,mul_eq_one_comm.mp hq,hz.symm⟩
  rw [averageMixing,Modes.mixing_independent _ F]
  exact rank_of_loops F hv hl

end SpectralMixing.Layers
end
