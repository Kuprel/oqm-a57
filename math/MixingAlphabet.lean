import math.MixingBasis

/-!
# A finite supply of squared coordinates

These finite sets use only a vertex type. Start with independent choices of
terms in a permutation expansion, interpolate at their real roots, and
allow independently bounded integers for the resulting polynomial moments.
No adjacency matrix or graph enters the definitions of the alphabets.
-/

set_option autoImplicit false
noncomputable section
namespace SpectralMixing.Alphabet
open Matrix Finset Polynomial

variable (V : Type*) [Fintype V] [DecidableEq V]

/-- The signed monomial contributed by a permutation if its nonfixed pairs
are present. The identity term is the unique one of full degree. -/
def term (σ : Equiv.Perm V) : ℝ[X] :=
  Equiv.Perm.sign σ • ∏ i, if σ i = i then X else (-1 : ℝ[X])

/-- Independent subsets of permutation terms. Different subsets often give
the same polynomial. The empty subset is harmless since zero has no listed roots. -/
def polynomials : Finset ℝ[X] :=
  (univ : Finset (Equiv.Perm V)).powerset.image (fun S => ∑ σ ∈ S, term V σ)

/-- All partial weighted sums with integer inputs between zero and n^k. -/
def sums (n : ℕ) (p : ℝ[X]) : ℕ → Finset ℝ
  | 0 => {0}
  | k + 1 => (sums n p k).biUnion fun z =>
      (range (n^k + 1)).image fun d : ℕ => z + p.coeff k * (d : ℝ)

def samples (n : ℕ) (p : ℝ[X]) : Finset ℝ :=
  let E := p.roots.toFinset
  E.biUnion fun r =>
    let q := Lagrange.interpolate E id (fun t => if t = r then (1 : ℝ) else 0)
    sums n q (q.natDegree + 1)

/-- A finite, graph-independent alphabet for squared coordinates. -/
def weights : Finset ℝ :=
  insert 0 ((polynomials V).biUnion (samples (Fintype.card V)))

/-- Reparametrize a nonconstant column using its values at two anchors. -/
def levels : Finset ℝ :=
  (weights V).biUnion fun a => (weights V).biUnion fun b =>
    (weights V).image fun c => (c - a) / (b - a)

variable {V} (G : SimpleGraph V) [DecidableRel G.Adj]

theorem charpoly_mem : (G.adjMatrix ℝ).charpoly ∈ polynomials V := by
  classical
  let active := fun σ : Equiv.Perm V => ∀ i, σ i ≠ i → G.Adj (σ i) i
  refine mem_image.mpr ⟨univ.filter active, mem_powerset.mpr (subset_univ _), ?_⟩
  rw [Matrix.charpoly, Matrix.det_apply, sum_filter]
  refine sum_congr rfl fun σ _ => ?_
  split
  next h =>
    unfold term
    apply congrArg (fun p : ℝ[X] => Equiv.Perm.sign σ • p)
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : σ i = i
    · rw [hi, charmatrix_apply_eq]
      simp [SimpleGraph.adjMatrix_apply]
    · rw [if_neg hi, charmatrix_apply_ne _ _ _ hi]
      simp [SimpleGraph.adjMatrix_apply, h i hi]
  next h =>
    push Not at h
    obtain ⟨i, hi, hn⟩ := h
    have hz : (G.adjMatrix ℝ).charmatrix (σ i) i = 0 := by
      rw [charmatrix_apply_ne _ _ _ hi]
      simp [SimpleGraph.adjMatrix_apply, hn]
    rw [prod_eq_zero (f := fun j => (G.adjMatrix ℝ).charmatrix (σ j) j) (mem_univ i) hz, smul_zero]

theorem power_bound (k : ℕ) (u v : V) :
    ∃ d : ℕ, d ≤ Fintype.card V ^ k ∧ (G.adjMatrix ℝ ^ k) u v = d := by
  induction k generalizing u v with
  | zero =>
    by_cases h : u = v
    · exact ⟨1, by simp, by simp [h]⟩
    · exact ⟨0, Nat.zero_le _, by simp [h]⟩
  | succ k ih =>
    choose d hd h using fun i => ih u i
    let e := fun i => if G.Adj i v then d i else 0
    refine ⟨∑ i, e i, ?_, ?_⟩
    · rw [pow_succ, mul_comm]
      simpa only [card_univ, smul_eq_mul] using sum_le_card_nsmul univ e
        (Fintype.card V ^ k) (fun i _ => by unfold e; split; exact hd i; exact Nat.zero_le _)
    · rw [pow_succ, Matrix.mul_apply, Nat.cast_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [h i, SimpleGraph.adjMatrix_apply]
      by_cases hi : G.Adj i v <;> simp [e,hi]

theorem sum_mem (p : ℝ[X]) (u : V) (k : ℕ) :
    (∑ j ∈ range k, p.coeff j * (G.adjMatrix ℝ ^ j) u u) ∈ sums (Fintype.card V) p k := by
  induction k with
  | zero => simp [sums]
  | succ k ih =>
    rw [sums, sum_range_succ]
    obtain ⟨d,hd,h⟩ := power_bound G k u u
    exact mem_biUnion.mpr ⟨_,ih,mem_image.mpr ⟨d,mem_range.mpr (Nat.lt_succ_of_le hd),
      by rw [h]⟩⟩

theorem proj_mem (r : ℝ) (u : V) :
    (modes (adjacency_hermitian G)).proj r u u ∈ weights V := by
  let E := (G.adjMatrix ℝ).charpoly.roots.toFinset
  let D := modes (adjacency_hermitian G)
  have he (i : V) : D.energy i ∈ E := by
    unfold E
    rw [Multiset.mem_toFinset,
      (adjacency_hermitian G).roots_charpoly_eq_eigenvalues]
    exact Multiset.mem_map.mpr ⟨i, mem_univ i, by simp [D,modes]⟩
  change D.proj r u u ∈ _
  rw [weights, mem_insert]
  by_cases hr : r ∈ E
  · right
    refine mem_biUnion.mpr ⟨_,charpoly_mem G,mem_biUnion.mpr ⟨r,hr,?_⟩⟩
    rw [D.proj_as_poly E he]
    exact sum_mem G _ _ _
  · left
    have hn (i : V) : D.energy i ≠ r := fun e => hr (e ▸ he i)
    simp [Modes.proj, hn]

/-- In a split basis each nonzero entry accounts for the whole local weight
of its eigenvalue, even when that eigenvalue has multiplicity two. -/
theorem square_mem (D : Modes (G.adjMatrix ℝ)) (hs : D.Split) (u i : V) :
    (D.Q u i)^2 ∈ weights V := by
  by_cases hi : D.Q u i = 0
  · simp [hi, weights]
  have h := proj_mem G (D.energy i) u
  rw [Modes.proj_independent _ D, Modes.proj, sum_eq_single i] at h
  · simpa only [sq] using h
  · intro j hj hji
    have hj0 := (mul_eq_zero.mp (hs j i hji (mem_filter.mp hj).2 u)).resolve_right hi
    rw [hj0,zero_mul]
  · simp

theorem level_mem {a b c : ℝ} (ha : a ∈ weights V) (hb : b ∈ weights V)
    (hc : c ∈ weights V) : (c-a)/(b-a) ∈ levels V :=
  mem_biUnion.mpr ⟨a, ha, mem_biUnion.mpr ⟨b,hb,mem_image.mpr ⟨c,hc,rfl⟩⟩⟩

end SpectralMixing.Alphabet
end
