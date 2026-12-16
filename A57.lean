import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-! Rank two for a finite family in a hyperplane of constant mass. -/
noncomputable section
namespace A57
open Matrix Module Submodule
variable {V W : Type*} [Fintype V] [Fintype W]

/-- The profiles lie on an affine line, with at least two different points. -/
def OnLine (f : V → W → ℝ) : Prop :=
  ∃ a b, f a ≠ f b ∧ ∀ v, ∃ t : ℝ, ∀ i, f v i = (1 - t) * f a i + t * f b i

/-- A relation identifies precisely two classes, represented by a and b. -/
def TwoClasses (R : V → V → Prop) : Prop :=
  ∃ a b, ¬R a b ∧ ∀ v, R v a ∨ R v b

variable (X : Matrix V W ℝ) (L : (W → ℝ) →ₗ[ℝ] ℝ)
    (hL : ∀ v, L (X.row v) = 1)

omit [Fintype V] [Fintype W] in
include hL in
theorem pair_dim {a b : V} (hne : X.row a ≠ X.row b) :
    finrank ℝ (span ℝ ({X.row a, X.row b} : Set (W → ℝ))) = 2 := by
  have h : LinearIndependent ℝ ![X.row a, X.row b] := by
    rw [linearIndependent_fin2]
    change X.row b ≠ 0 ∧ ∀ t : ℝ, t • X.row b ≠ X.row a
    refine ⟨fun hz => ?_, fun t ht => ?_⟩
    · have := hL b
      simp [hz] at this
    · have he := congrArg L ht
      simp only [map_smul, hL, smul_eq_mul, mul_one] at he
      exact hne (by simpa [he] using ht.symm)
  rw [← Matrix.range_cons_cons_empty (X.row a) (X.row b) ![]]
  exact finrank_span_eq_card h

include hL in
theorem line_through (hr : X.rank = 2) {a b : V} (hne : X.row a ≠ X.row b)
    (v : V) : ∃ t : ℝ, ∀ i, X v i = (1-t)*X a i + t*X b i := by
  have hle : span ℝ ({X.row a, X.row b} : Set (W → ℝ)) ≤ span ℝ (Set.range X.row) :=
    span_mono (by simp [Set.insert_subset_iff])
  rw [rank_eq_finrank_span_row] at hr
  have he := Submodule.eq_of_le_of_finrank_eq hle ((pair_dim X L hL hne).trans hr.symm)
  have hm : X.row v ∈ span ℝ ({X.row a, X.row b} : Set (W → ℝ)) := by
    rw [he]
    exact subset_span (Set.mem_range_self _)
  obtain ⟨s,t,h⟩ := mem_span_pair.mp hm
  have hst := congrArg L h
  simp only [map_add, map_smul, hL, smul_eq_mul, mul_one] at hst
  refine ⟨t, fun i => ?_⟩
  rw [show 1 - t = s by linarith]
  exact congrFun h.symm i

include hL in
theorem rank_two_iff_line [Nonempty V] : X.rank = 2 ↔ OnLine X.row := by
  constructor
  · intro hr
    have hd : ∃ a b, X.row a ≠ X.row b := by
      by_contra! h
      obtain ⟨a⟩ := ‹Nonempty V›
      have hle : span ℝ (Set.range X.row) ≤ span ℝ ({X.row a} : Set (W → ℝ)) :=
        span_mono (by rintro _ ⟨b,rfl⟩; exact Set.mem_singleton_iff.mpr (h b a))
      have ha : X.row a ≠ 0 := by
        intro hzero
        have := hL a
        simp [hzero] at this
      have hdim := Submodule.finrank_mono hle
      rw [finrank_span_singleton ha] at hdim
      rw [rank_eq_finrank_span_row] at hr
      omega
    obtain ⟨a,b,hne⟩ := hd
    exact ⟨a,b,hne,line_through X L hL hr hne⟩
  · rintro ⟨a,b,hne,h⟩
    rw [rank_eq_finrank_span_row, ← pair_dim X L hL hne]
    apply congrArg (fun S : Submodule ℝ (W → ℝ) => finrank ℝ S)
    apply le_antisymm
    · apply span_le.mpr
      rintro _ ⟨v,rfl⟩
      obtain ⟨t,ht⟩ := h v
      exact mem_span_pair.mpr ⟨1-t,t,funext fun i => (ht i).symm⟩
    · exact span_mono (by simp [Set.insert_subset_iff])

end A57
end

/-! The genuine spectral-projector definition of average mixing and its Gram representation. -/
noncomputable section
namespace A57
open Matrix Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A real orthogonal diagonalization of A. Both identities follow from unitarity. -/
structure Modes (A : Matrix V V ℝ) where
  energy : V → ℝ
  Q : Matrix V V ℝ
  cols : Qᵀ * Q = 1
  rows : Q * Qᵀ = 1
  decomp : A = Q * diagonal energy * Qᵀ

variable {A : Matrix V V ℝ}

/-- Mathlib's spectral theorem supplies all data, including in repeated eigenspaces. -/
def modes (hA : A.IsHermitian) : Modes A where
  energy := hA.eigenvalues
  Q := hA.eigenvectorUnitary
  cols := by
    simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hA.eigenvectorUnitary
  rows := by
    simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hA.eigenvectorUnitary
  decomp := by
    simpa only [Unitary.conjStarAlgAut_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp]
      using hA.spectral_theorem

namespace Modes
variable (D : Modes A)

/-- Entry of the orthogonal projector onto the *whole* eigenspace of energy r. -/
def proj (r : ℝ) (u v : V) : ℝ :=
  ∑ i : V with D.energy i = r, D.Q u i * D.Q v i

/-- Sum of the entrywise squares of the distinct orthogonal projectors. -/
def mixing : Matrix V V ℝ :=
  Matrix.of fun u v => ∑ r ∈ univ.image D.energy, D.proj r u v ^ 2

/-- Each row records all within-eigenspace products of coordinates. -/
def feature : Matrix V (V × V) ℝ :=
  Matrix.of fun u ij =>
    if D.energy ij.1 = D.energy ij.2 then D.Q u ij.1 * D.Q u ij.2 else 0

theorem gram : D.mixing = D.feature * D.featureᵀ := by
  ext u v
  let f := fun i => D.Q u i * D.Q v i
  have h : ∀ r, D.proj r u v ^ 2 =
      ∑ i : V with D.energy i = r, f i * D.proj (D.energy i) u v := by
    intro r
    rw [sq]
    change (∑ i : V with D.energy i = r, f i) * _ = _
    rw [sum_mul]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  simp only [mixing, of_apply, h, mul_apply, transpose_apply, Fintype.sum_prod_type]
  rw [sum_fiberwise_of_maps_to (g := D.energy) (fun _ hi => mem_image_of_mem _ hi)]
  apply sum_congr rfl
  intro i _
  simp only [proj, sum_filter, Finset.mul_sum, feature, of_apply, f]
  apply sum_congr rfl
  intro j _
  by_cases e : D.energy i = D.energy j
  · simp only [e, ↓reduceIte]
    ring
  · simp [e, Ne.symm e]

theorem mixing_rank : D.mixing.rank = D.feature.rank := by
  rw [D.gram, Matrix.rank_self_mul_transpose]

def mass (V : Type*) [Fintype V] : ((V × V) → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ i, f (i,i)
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.mul_sum]

theorem mass_one (u : V) : mass V (D.feature.row u) = 1 := by
  have h := congrArg (fun B : Matrix V V ℝ => B u u) D.rows
  simpa [mass, feature, Matrix.mul_apply] using h

theorem mixing_line [Nonempty V] : D.mixing.rank = 2 ↔ OnLine D.feature.row := by
  rw [D.mixing_rank, rank_two_iff_line D.feature (mass V) D.mass_one]

theorem pow_decomp (k : ℕ) : A ^ k = D.Q * diagonal (D.energy ^ k) * D.Qᵀ := by
  induction k with
  | zero => simp [D.rows]
  | succ k ih =>
    rw [pow_succ, ih]
    conv_lhs => rhs; rw [D.decomp]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc D.Qᵀ, ← Matrix.mul_assoc D.Qᵀ, D.cols,
      one_mul, ← Matrix.mul_assoc, Matrix.mul_assoc D.Q (diagonal _), diagonal_mul_diagonal,
      pow_succ]
    rfl

theorem power_entry (k : ℕ) (u v : V) :
    (A ^ k) u v = ∑ i, D.Q u i * D.energy i ^ k * D.Q v i := by
  rw [D.pow_decomp, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Pi.pow_apply, transpose_apply]

end Modes
end A57
end

/-! A two-dimensional eigenspace forces affine profiles to take just two values. -/
noncomputable section
namespace A57.Modes
open Matrix Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ} (D : Modes A)

theorem cross {i j : V} (h : i ≠ j) : ∑ a, D.Q a i * D.Q a j = 0 := by
  have eq := congrArg (fun M : Matrix V V ℝ => M i j) D.cols
  simpa [mul_apply, Matrix.one_apply, h] using eq

theorem norm_sq (i : V) : ∑ a, D.Q a i * D.Q a i = 1 := by
  have eq := congrArg (fun M : Matrix V V ℝ => M i i) D.cols
  simpa [mul_apply] using eq

/-- Two orthonormal columns have an invertible two-row restriction. -/
theorem minor_exists {i j : V} (hne : i ≠ j) :
    ∃ a b, D.Q a i * D.Q b j - D.Q a j * D.Q b i ≠ 0 := by
  by_contra! h
  have hz (a : V) : D.Q a i = 0 := by
    have hs : D.Q a i * (∑ b, D.Q b j * D.Q b j) -
        D.Q a j * (∑ b, D.Q b i * D.Q b j) = 0 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← sum_sub_distrib]
      exact sum_eq_zero fun b _ => by linear_combination D.Q b j * h a b
    simpa [D.norm_sq, D.cross hne] using hs
  have hh := D.norm_sq i
  simp [hz] at hh

/-- Interpolating a 2 by 2 outer product on a line gives a quadratic determinant. -/
theorem outer_det {x y u v a b t : ℝ}
    (h₁ : x*x = (1-t)*(u*u) + t*(a*a))
    (h₂ : y*y = (1-t)*(v*v) + t*(b*b))
    (h₃ : x*y = (1-t)*(u*v) + t*(a*b)) :
    t * (1-t) * (u*b-v*a)^2 = 0 := by
  have h : x*x*(y*y) - x*y*(x*y) = 0 := by ring
  rw [h₁, h₂, h₃] at h
  convert h using 1
  ring

theorem feature_eq_iff (u v : V) :
    D.feature.row u = D.feature.row v ↔
      ∀ i j, D.energy i = D.energy j → D.Q u i * D.Q u j = D.Q v i * D.Q v j := by
  constructor
  · intro h i j e
    simpa [feature, e] using congrFun h (i,j)
  · intro h
    funext ⟨i,j⟩
    by_cases e : D.energy i = D.energy j
    · simp [feature, e, h i j e]
    · simp [feature, e]

theorem repeated_iff [Nonempty V] (h : ¬Function.Injective D.energy) :
    D.mixing.rank = 2 ↔ TwoClasses (fun u v => D.feature.row u = D.feature.row v) := by
  constructor
  · intro hr
    unfold Function.Injective at h
    push Not at h
    obtain ⟨i,j,he,hij⟩ := h
    obtain ⟨a,b,hd⟩ := D.minor_exists hij
    have hab : D.feature.row a ≠ D.feature.row b := by
      intro heq
      have hf := (D.feature_eq_iff a b).mp heq
      apply hd
      apply sq_eq_zero_iff.mp
      have h₁ := hf i i rfl
      have h₂ := hf j j rfl
      have h₃ := hf i j he
      linear_combination (D.Q b j)^2 * h₁ + (D.Q b i)^2 * h₂ -
        2 * D.Q b i * D.Q b j * h₃
    refine ⟨a,b,hab,fun v => ?_⟩
    obtain ⟨t,ht⟩ := line_through D.feature (mass V) D.mass_one
      (D.mixing_rank.symm.trans hr : D.feature.rank = 2) hab v
    have hp (k l : V) (e : D.energy k = D.energy l) :
        D.Q v k * D.Q v l =
          (1-t)*(D.Q a k * D.Q a l) + t*(D.Q b k * D.Q b l) := by
      simpa [feature, e] using ht (k,l)
    have hz := outer_det (hp i i rfl) (hp j j rfl) (hp i j he)
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (pow_ne_zero 2 hd)) with e|e
    · left
      funext w
      simpa [e] using ht w
    · right
      funext w
      simpa [(sub_eq_zero.mp e).symm] using ht w
  · rintro ⟨a,b,hab,h⟩
    refine D.mixing_line.mpr ⟨a,b,hab,fun v => ?_⟩
    rcases h v with hv|hv
    · exact ⟨0,fun w => by rw [hv]; simp⟩
    · exact ⟨1,fun w => by rw [hv]; simp⟩

end A57.Modes
end

/-! Strong cospectrality as a finite linear system in ordinary walk counts. -/
noncomputable section
namespace A57
open Matrix Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}

/-- The same linear combination of the first n powers sends eᵤ to eᵥ and eᵥ to eᵤ. -/
def WalkSwap (A : Matrix V V ℝ) (u v : V) : Prop :=
  ∃ c : ℕ → ℝ,
    (∀ z, ∑ k ∈ range (Fintype.card V), c k * (A ^ k) z u = (1 : Matrix V V ℝ) z v) ∧
    (∀ z, ∑ k ∈ range (Fintype.card V), c k * (A ^ k) z v = (1 : Matrix V V ℝ) z u)

namespace Modes
variable (D : Modes A)

/-- Interpolation uses distinct energies even when some eigenvalues repeat. -/
theorem realize [Nonempty V] (s : ℝ → ℝ) :
    ∃ c : ℕ → ℝ, ∀ i, ∑ k ∈ range (Fintype.card V), c k * D.energy i ^ k = s (D.energy i) := by
  let S := univ.image D.energy
  let p := Lagrange.interpolate S id s
  have hp : p.natDegree < Fintype.card V := by
    by_cases hz : p = 0
    · simpa [hz] using (Fintype.card_pos (α := V))
    have hdeg : p.degree < ↑S.card :=
      Lagrange.degree_interpolate_lt s (Set.injOn_id _)
    have hc : S.card ≤ Fintype.card V := Finset.card_image_le
    exact ((Polynomial.natDegree_lt_iff_degree_lt hz).mpr hdeg).trans_le hc
  refine ⟨p.coeff, fun i => ?_⟩
  rw [← Polynomial.eval_eq_sum_range' hp]
  exact Lagrange.eval_interpolate_at_node (v := id) s (Set.injOn_id _)
    (show D.energy i ∈ S from mem_image_of_mem _ (mem_univ i))

theorem power_left (u i : V) (k : ℕ) :
    ∑ z, D.Q z i * (A ^ k) z u = D.energy i ^ k * D.Q u i := by
  change (D.Qᵀ * A ^ k) i u = _
  rw [D.pow_decomp, ← Matrix.mul_assoc, ← Matrix.mul_assoc, D.cols, one_mul,
    Matrix.diagonal_mul, Pi.pow_apply, transpose_apply]

theorem filter_forward (u v : V) (c : ℕ → ℝ)
    (h : ∀ z, ∑ k ∈ range (Fintype.card V), c k * (A ^ k) z u = (1 : Matrix V V ℝ) z v)
    (i : V) :
    (∑ k ∈ range (Fintype.card V), c k * D.energy i ^ k) * D.Q u i = D.Q v i := by
  calc
    _ = ∑ k ∈ range (Fintype.card V), c k * ∑ z, D.Q z i * (A ^ k) z u := by
      simp only [D.power_left, Finset.sum_mul, mul_assoc]
    _ = ∑ z, D.Q z i * ∑ k ∈ range (Fintype.card V), c k * (A ^ k) z u := by
      simp only [Finset.mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = D.Q v i := by simp [h, Matrix.one_apply]

theorem filter_backward (u v : V) (c : ℕ → ℝ)
    (h : ∀ i, (∑ k ∈ range (Fintype.card V), c k * D.energy i ^ k) * D.Q u i = D.Q v i)
    (z : V) :
    ∑ k ∈ range (Fintype.card V), c k * (A ^ k) z u = (1 : Matrix V V ℝ) z v := by
  calc
    _ = ∑ i, D.Q z i *
          ((∑ k ∈ range (Fintype.card V), c k * D.energy i ^ k) * D.Q u i) := by
      simp only [D.power_entry, Finset.sum_mul, Finset.mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = _ := by
      simp only [h]
      exact congrArg (fun B : Matrix V V ℝ => B z v) D.rows

/-- Within one energy block, equal outer products force one common sign. -/
theorem signs (u v : V) (h : D.feature.row u = D.feature.row v) :
    ∃ s : ℝ → ℝ, ∀ i, s (D.energy i) * D.Q u i = D.Q v i ∧
                         s (D.energy i) * D.Q v i = D.Q u i := by
  classical
  have hf := (D.feature_eq_iff u v).mp h
  let good := fun r => ∀ i, D.energy i = r → D.Q u i = D.Q v i
  refine ⟨fun r => if good r then 1 else -1, fun i => ?_⟩
  by_cases he : good (D.energy i)
  · simp [he, he i rfl]
  · simp only [if_neg he]
    unfold good at he
    push Not at he
    obtain ⟨j,hj,hd⟩ := he
    have hneg := (mul_self_eq_mul_self_iff.mp (hf j j rfl)).resolve_left hd
    have hzero : D.Q v j ≠ 0 := by
      intro hv
      apply hd
      simp [hneg, hv]
    have hprod := hf j i hj
    rw [hneg, neg_mul] at hprod
    have hi : D.Q u i = -D.Q v i := by
      apply mul_left_cancel₀ hzero
      rw [mul_neg, ← hprod, neg_neg]
    simp [hi]

theorem swap_iff [Nonempty V] (u v : V) :
    WalkSwap A u v ↔ D.feature.row u = D.feature.row v := by
  constructor
  · rintro ⟨c,h₁,h₂⟩
    apply (D.feature_eq_iff u v).mpr
    intro i j he
    have hu := D.filter_forward u v c h₁ i
    have hv := D.filter_forward v u c h₂ j
    rw [he] at hu
    rw [← hu, ← hv]
    ring
  · intro h
    obtain ⟨s,hs⟩ := D.signs u v h
    obtain ⟨c,hc⟩ := D.realize s
    exact ⟨c, D.filter_backward u v c fun i => by rw [hc, (hs i).1],
      D.filter_backward v u c fun i => by rw [hc, (hs i).2]⟩

end Modes
end A57
end

/-! With simple spectrum, closed walks of lengths zero through n minus one suffice. -/
noncomputable section
namespace A57
open Matrix Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}

def returns (A : Matrix V V ℝ) (v : V) (k : Fin (Fintype.card V)) : ℝ :=
  (A ^ (k : ℕ)) v v

namespace Modes
variable (D : Modes A)

/-- The Vandermonde system separates the diagonal weights. -/
theorem moments_zero (hinj : Function.Injective D.energy) (f : V → ℝ)
    (h : ∀ k : Fin (Fintype.card V), ∑ i, f i * D.energy i ^ (k : ℕ) = 0) :
    ∀ i, f i = 0 := by
  let e := (Fintype.equivFin V).symm
  have hz : (f ∘ e) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (hinj.comp e.injective)
    intro k
    exact (Fintype.sum_equiv e _ (fun i => f i * D.energy i ^ (k : ℕ))
      (fun _ => rfl)).trans (h k)
  intro i
  obtain ⟨j,rfl⟩ := e.surjective i
  exact congrFun hz j

theorem moment_line (hinj : Function.Injective D.energy) (u a b : V) (t : ℝ) :
    (∀ k, returns A u k = (1-t)*returns A a k + t*returns A b k) ↔
    (∀ z, D.feature.row u z = (1-t)*D.feature.row a z + t*D.feature.row b z) := by
  let f (i : V) := D.Q u i * D.Q u i - ((1-t)*(D.Q a i * D.Q a i) + t*(D.Q b i * D.Q b i))
  have hsum (k : Fin (Fintype.card V)) :
      ∑ i, f i * D.energy i ^ (k : ℕ) =
        returns A u k - ((1-t)*returns A a k + t*returns A b k) := by
    simp only [returns, D.power_entry, Finset.mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by dsimp [f]; ring
  constructor
  · intro h
    have hz : ∀ i, f i = 0 := D.moments_zero hinj f fun k => by rw [hsum, h, sub_self]
    rintro ⟨i,j⟩
    by_cases hij : D.energy i = D.energy j
    · obtain rfl := hinj hij
      simpa [feature] using (sub_eq_zero.mp (hz i))
    · simp [feature, hij]
  · intro h k
    have hz (i : V) : f i = 0 := by
      apply sub_eq_zero.mpr
      simpa [feature] using h (i,i)
    apply sub_eq_zero.mp
    rw [← hsum]
    simp [hz]

theorem moment_eq (hinj : Function.Injective D.energy) (u v : V) :
    returns A u = returns A v ↔ D.feature.row u = D.feature.row v := by
  simpa [funext_iff] using D.moment_line hinj u v v 0

theorem simple_iff [Nonempty V] (hinj : Function.Injective D.energy) :
    D.mixing.rank = 2 ↔ OnLine (returns A) := by
  rw [D.mixing_line]
  unfold OnLine
  simp only [ne_eq, D.moment_line hinj, D.moment_eq hinj]

end Modes
end A57
end

/-! Rank-two average mixing on finite graphs, expressed using ordinary walk counts. -/
noncomputable section
namespace A57
open Matrix
variable {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}

/-- The test uses the characteristic polynomial and powers of A only. -/
def RankTwoTest (A : Matrix V V ℝ) : Prop :=
  (A.charpoly.roots.Nodup ∧ OnLine (returns A)) ∨
  (¬A.charpoly.roots.Nodup ∧ TwoClasses (WalkSwap A))

theorem simple_roots (hA : A.IsHermitian) :
    A.charpoly.roots.Nodup ↔ Function.Injective (modes hA).energy := by
  rw [hA.roots_charpoly_eq_eigenvalues, Multiset.nodup_map_iff_inj_on Finset.univ.nodup]
  simp [RCLike.ofReal_real_eq_id, Function.Injective, modes]

/-- Every nonempty real symmetric matrix satisfies the recognition theorem. -/
theorem symmetric_classification [Nonempty V] (hA : A.IsHermitian) :
    (modes hA).mixing.rank = 2 ↔ RankTwoTest A := by
  unfold RankTwoTest
  rw [simple_roots hA]
  by_cases hi : Function.Injective (modes hA).energy
  · simpa only [hi, true_and, not_true_eq_false, false_and, or_false]
      using (modes hA).simple_iff hi
  · simp only [hi, false_and, not_false_eq_true, true_and, false_or]
    rw [(modes hA).repeated_iff hi]
    unfold TwoClasses
    simp only [(modes hA).swap_iff]

variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] in
theorem adjacency_hermitian : (G.adjMatrix ℝ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact G.isSymm_adjMatrix

/-- The catalogue's sum of the entrywise squares of the spectral projectors. -/
def averageMixing : Matrix V V ℝ := (modes (adjacency_hermitian G)).mixing

/-- A57, rank-two part. Connectivity is unnecessary. -/
theorem rank_two [Nonempty V] :
    (averageMixing G).rank = 2 ↔ RankTwoTest (G.adjMatrix ℝ) :=
  symmetric_classification (adjacency_hermitian G)

/-- The matrix entries used by both tests count ordinary walks. -/
theorem count_walks (u v : V) (k : ℕ) :
    (G.adjMatrix ℝ ^ k) u v =
      (Fintype.card {p : G.Walk u v | p.length = k} : ℝ) :=
  SimpleGraph.adjMatrix_pow_apply_eq_card_walk k u v

end A57
end
