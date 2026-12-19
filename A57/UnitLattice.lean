import A57.Geometry
import math.MixingLayers

/-!
# Integral spectra and their marked lattice

For an orthogonal frame Q, the additive group consists of the multipliers
acting integrally on the vertex lattice and having zero diagonal. Its mark
is the square of the transform of the constant vector. These two pieces of
data suffice to recover all binary elements by the geometry in Geometry.lean.
-/

set_option autoImplicit false
noncomputable section
namespace A57.Order
open Matrix Finset SpectralMixing SpectralMixing.Layers
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] (Q : Matrix V V ℝ)

def whole (a : ℝ) : Prop := ∃ k : ℤ, a = (k : ℝ)

theorem whole_add {a b : ℝ} (h : whole a) (g : whole b) : whole (a+b) := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := g
  exact ⟨i+j, by simp⟩

theorem whole_neg {a : ℝ} (h : whole a) : whole (-a) := by
  obtain ⟨i,rfl⟩ := h
  exact ⟨-i, by simp⟩

def spectrum : AddSubgroup (V → ℝ) where
  carrier := {z | (∀ u, form Q z u u = 0) ∧ ∀ u v, whole (form Q z u v)}
  zero_mem' := by
    simp [whole]
    exact fun _ _ => ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨ha,hi⟩ ⟨hb,hj⟩
    exact ⟨fun u => by rw [map_add,Matrix.add_apply,ha,hb,add_zero],
      fun u v => by rw [map_add,Matrix.add_apply]; exact whole_add (hi u v) (hj u v)⟩
  neg_mem' := by
    rintro a ⟨ha,hi⟩
    exact ⟨fun u => by rw [map_neg,Matrix.neg_apply,ha,neg_zero],
      fun u v => by rw [map_neg,Matrix.neg_apply]; exact whole_neg (hi u v)⟩

def squaredSums (i : V) : ℝ := (∑ u, Q u i)^2

theorem mark_eq (z : V → ℝ) :
    squaredSums Q ⬝ᵥ z = ∑ u, ∑ v, form Q z u v := by
  simp only [dotProduct,squaredSums,entry,sq,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun v _ => sum_congr rfl fun i _ => by ring

variable {Q} (hq : Qᵀ * Q = 1)
include hq in
theorem metric_eq (z : V → ℝ) :
    z ⬝ᵥ z = ∑ u, ∑ v, (form Q z u v)^2 := by
  let M := form Q z
  have sym : Mᵀ = M := (full_space hq).symmetric M ⟨z,rfl⟩
  have hh : Mᵀ * M = Q * diagonal (fun i => z i*z i) * Qᵀ := by
    rw [sym]
    change (Q * diagonal z * Qᵀ) * (Q * diagonal z * Qᵀ) = _
    simp only [Matrix.mul_assoc,← Matrix.mul_assoc Qᵀ Q,hq,Matrix.one_mul,
      ← Matrix.mul_assoc (diagonal z) (diagonal z),diagonal_mul_diagonal]
  have he : trace (Mᵀ * M) = z ⬝ᵥ z := by
    rw [hh,trace_mul_comm,← Matrix.mul_assoc,hq,one_mul,trace_diagonal]
    rfl
  rw [← he,trace]
  change (∑ i, (Mᵀ * M) i i) = ∑ u, ∑ v, (M u v)^2
  simp only [Matrix.mul_apply,transpose_apply,sq]
  rw [sum_comm]

theorem lower {a : ℝ} (h : whole a) : a ≤ a^2 := by
  obtain ⟨i,rfl⟩ := h
  rcases (show i ≤ 0 ∨ 1 ≤ i by omega) with h|h
  · exact (show (i : ℝ) ≤ 0 by exact_mod_cast h).trans (sq_nonneg _)
  · have hh : (1 : ℝ) ≤ i := by exact_mod_cast h
    nlinarith

theorem equal_iff (a : ℝ) : a = a^2 ↔ a = 0 ∨ a = 1 := by
  constructor
  · intro he
    have : a*(a-1) = 0 := by nlinarith
    exact (mul_eq_zero.mp this).imp_right sub_eq_zero.mp
  · rintro (rfl|rfl) <;> simp

def geometry (hq : Qᵀ * Q = 1) : A57.Marked V where
  lattice := spectrum Q
  mark := squaredSums Q
  integral := by
    intro x hx
    have h : ∀ u v, whole (form Q x u v) := hx.2
    unfold whole at h
    choose k hk using h
    refine ⟨∑ u, ∑ v, (k u v).natAbs^2,?_⟩
    rw [metric_eq hq]
    simp only [Nat.cast_sum, Nat.cast_pow]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    rw [hk]
    have e := Int.natAbs_sq (k u v)
    simpa only [Int.cast_pow,Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℝ)) e.symm
  support := by
    intro x hx
    rw [metric_eq hq,mark_eq]
    exact sum_le_sum fun u _ => sum_le_sum fun v _ => lower (hx.2 u v)

/-- A criterion on the spectrum with no binary condition on its left side. -/
theorem clique_iff (z : V → ℝ) :
    (geometry hq).Built z ↔
      (∀ u, form Q z u u = 0) ∧ ∀ u v, form Q z u v = 0 ∨ form Q z u v = 1 := by
  rw [Marked.assembly]
  change (z ∈ spectrum Q ∧ squaredSums Q ⬝ᵥ z = z ⬝ᵥ z) ↔ _
  rw [mark_eq,metric_eq hq]
  constructor
  · rintro ⟨hz,he⟩
    have le (u v : V) : form Q z u v ≤ (form Q z u v)^2 := lower (hz.2 u v)
    have e := (sum_eq_sum_iff_of_le (fun u (_ : u ∈ univ) =>
      sum_le_sum (fun v (_ : v ∈ univ) => le u v))).mp he
    refine ⟨hz.1, fun u v => (equal_iff _).mp ?_⟩
    exact (sum_eq_sum_iff_of_le (fun w (_ : w ∈ univ) =>
      le u w)).mp (e u (mem_univ _)) v (mem_univ _)
  · rintro ⟨hd,hb⟩
    refine ⟨⟨hd,?_⟩,sum_congr rfl fun u _ => sum_congr rfl fun v _ =>
      (equal_iff _).mpr (hb u v)⟩
    intro u v
    rcases hb u v with h|h
    · exact ⟨0,by simpa using h⟩
    · exact ⟨1,by simpa using h⟩

end A57.Order
end
