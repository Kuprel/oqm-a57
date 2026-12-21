import A57.RootInverse

/-!
# The boundary of a rank-two graph

Use spectral coordinates for the symmetric shift of the moment space.
Only three vectors are specified. Two are the marked vertices, and the
third is the total of the vertex vectors. The ambient integral lattice
is allowed to vary. No other vertices or edges occur in the input.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Boundary
open Matrix Finset A57.Order
open scoped Classical

variable {V : Type*} [Fintype V]

structure Data (V : Type*) [Fintype V] where
  z : V → ℝ
  a : V → ℝ
  b : V → ℝ
  j : V → ℝ
  aa : a ⬝ᵥ a = 1
  bb : b ⬝ᵥ b = 1
  ab : a ⬝ᵥ b = 0
  ja : j ⬝ᵥ a = 1
  jb : j ⬝ᵥ b = 1
  jj : j ⬝ᵥ j = (Fintype.card V : ℝ)
  varies : ∃ i, (a i)^2 ≠ (b i)^2
  cover : ∀ i, a i ≠ 0 ∨ b i ≠ 0
  common : ∃ i, a i ≠ 0 ∧ b i ≠ 0
  disjoint : ∀ i k, i ≠ k → z i = z k → a i * a k = 0 ∧ b i * b k = 0
  trace : ∑ i, z i = 0
  second : j ⬝ᵥ (z*j) = z ⬝ᵥ z

namespace Data
variable (D : Data V)

/-- Only the two endpoints are used if a root is repeated. -/
def Profile (x : V → ℝ) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (Function.Injective D.z ∨ t = 0 ∨ t = 1) ∧
    ∀ i, (x i)^2 = (1-t)*(D.a i)^2 + t*(D.b i)^2

def Candidate (x : V → ℝ) : Prop :=
  x ⬝ᵥ x = 1 ∧ D.j ⬝ᵥ x = 1 ∧ D.Profile x

theorem left : D.Candidate D.a :=
  ⟨D.aa,D.ja,0,le_rfl,zero_le_one,Or.inr (Or.inl rfl),by simp⟩

theorem right : D.Candidate D.b :=
  ⟨D.bb,D.jb,1,zero_le_one,le_rfl,Or.inr (Or.inr rfl),by simp⟩

variable {D} {x : V → ℝ}

theorem Profile.split (hx : D.Profile x) (i k : V) (hne : i ≠ k)
    (he : D.z i = D.z k) : x i * x k = 0 := by
  obtain ⟨t,_,_,ht,h⟩ := hx
  have hz := D.disjoint i k hne he
  suffices (x i * x k)^2 = 0 by exact sq_eq_zero_iff.mp this
  rw [mul_pow,h,h]
  rcases ht with inj | rfl | rfl
  · exact (hne (inj he)).elim
  · simp [← mul_pow,hz.1]
  · simp [← mul_pow,hz.2]

theorem Profile.sees (hx : D.Profile x) {i : V} (ha : D.a i ≠ 0) (hb : D.b i ≠ 0) :
    x i ≠ 0 := by
  obtain ⟨t,hl,hr,_,h⟩ := hx
  by_cases he : t = 1
  · simpa [he,hb] using show (x i)^2 ≠ 0 from by rw [h]; simp [he,hb]
  have hp : 0 < (x i)^2 := by
    rw [h]
    exact add_pos_of_pos_of_nonneg
      (mul_pos (sub_pos.mpr (lt_of_le_of_ne hr he)) (sq_pos_of_ne_zero ha))
      (mul_nonneg hl (sq_nonneg _))
  exact fun eq => by simp [eq] at hp

end Data

/-- An integral, shift-invariant extension of the three generating vectors. -/
structure Extension (D : Data V) where
  L : AddSubgroup (V → ℝ)
  a_mem : D.a ∈ L
  b_mem : D.b ∈ L
  j_mem : D.j ∈ L
  stable : ∀ x ∈ L, D.z*x ∈ L
  integral : ∀ x ∈ L, ∀ y ∈ L, whole (x ⬝ᵥ y)

namespace Extension
variable {D : Data V} (E : Extension D)

def shell : Set (V → ℝ) := {x | x ∈ E.L ∧ D.Candidate x}

def left : E.shell := ⟨D.a,E.a_mem,D.left⟩
def right : E.shell := ⟨D.b,E.b_mem,D.right⟩

theorem orthogonal (x y : E.shell) :
    x.val ⬝ᵥ y.val = if x = y then 1 else 0 := by
  split
  · next h => rw [h,y.property.2.1]
  next h =>
    refine unit_dot x.property.2.1 y.property.2.1
      (E.integral _ x.property.1 _ y.property.1) (fun he => h (Subtype.ext he)) ?_
    intro he
    have h1 := x.property.2.2.1
    rw [he,dotProduct_neg,y.property.2.2.1] at h1
    norm_num at h1

theorem independent : LinearIndependent ℝ (fun x : E.shell => x.val) := by
  refine linearIndependent_iff'.mpr fun s f he x hx => ?_
  have hz := congrArg (fun v => x.val ⬝ᵥ v) he
  simpa [dotProduct_sum,dotProduct_smul,E.orthogonal,hx] using hz

instance shellFinite : Finite ↥E.shell := E.independent.finite

theorem capacity : Nat.card ↥E.shell ≤ Fintype.card V := by
  let _ := Fintype.ofFinite ↥E.shell
  simpa only [Nat.card_eq_fintype_card,Module.finrank_pi] using
    E.independent.fintype_card_le_finrank

def Full : Prop := Nat.card ↥E.shell = Fintype.card V

theorem full_iff : E.Full ↔ Nonempty (V ≃ ↥E.shell) := by
  let _ := Fintype.ofFinite ↥E.shell
  rw [Full,Nat.card_eq_fintype_card,eq_comm,Fintype.card_eq]

variable [DecidableEq V] (e : V ≃ ↥E.shell)

def frame : Matrix V V ℝ := Matrix.of fun v i => (e v).val i

theorem rows : E.frame e * (E.frame e)ᵀ = 1 := by
  ext u v
  rw [Matrix.mul_apply,Matrix.one_apply]
  change (e u).val ⬝ᵥ (e v).val = _
  simp only [E.orthogonal,e.injective.eq_iff]

theorem columns : (E.frame e)ᵀ * E.frame e = 1 := mul_eq_one_comm.mp (E.rows e)

theorem expand (x : V → ℝ) :
    ∑ v, ((e v).val ⬝ᵥ x) • (e v).val = x := by
  funext i
  have h := expand_of_matrix (p := (1 : V → ℝ)) (by simp) (E.columns e)
    (x := fun v => (e v).val) (by simp [frame]) x i
  simpa only [pairing,one_mul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using h

theorem total : ∑ v, (e v).val = D.j := by
  have hj (v : V) : (e v).val ⬝ᵥ D.j = 1 := (dotProduct_comm _ _).trans (e v).property.2.2.1
  simpa only [hj,one_smul] using E.expand e D.j

include e in
/-- Saturation forces the entire extension, even if only integrality was imposed. -/
theorem dual (x : V → ℝ) : x ∈ E.L ↔ ∀ y ∈ E.L, whole (x ⬝ᵥ y) := by
  constructor
  · exact E.integral x
  · intro h
    have hi (v : V) : ∃ k : ℤ, (e v).val ⬝ᵥ x = k := by
      rw [dotProduct_comm]
      exact h _ (e v).property.1
    choose k hk using hi
    have he : (∑ v, k v • (e v).val) = x := by
      simpa only [hk,Int.cast_smul_eq_zsmul] using E.expand e x
    rw [← he]
    exact E.L.sum_mem fun v _ => E.L.zsmul_mem (e v).property.1 (k v)

end Extension
end A57.Boundary
end
