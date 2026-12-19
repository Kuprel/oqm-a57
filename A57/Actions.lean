import A57.UnitCodes

/-!
# Multipliers of the integral group

The lattice and its mark are computed from the group and its designated
units. The only linear equations in addition to preservation of the
integral group are the two endpoint trace equations.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Order
open Matrix Finset SpectralMixing SpectralMixing.Layers
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem marked_ext {D E : A57.Marked V} (hl : D.lattice = E.lattice)
    (hm : D.mark = E.mark) : D = E := by
  cases D
  cases E
  congr

namespace RootCode
variable (C : RootCode V)

def multiplier (z : V → ℝ) : Prop :=
  (∀ y ∈ C.units, z*y ∈ C.units) ∧ pairing C.p (C.point C.a) (z*C.point C.a) = 0 ∧
    pairing C.p (C.point C.b) (z*C.point C.b) = 0

def mark (i : V) : ℝ := (C.p i)^2 * (∑ u, C.point u i)^2

def distinctValues (z : V → ℝ) : Prop :=
  ∀ i j, i ≠ j → z i = z j → ∀ u, C.point u i * C.point u j = 0

def read (z : V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun u v => pairing C.p (C.point u) (z*C.point v)

theorem read_eq (z : V → ℝ) : C.read z = form C.frame z := by
  ext u v
  rw [entry]
  simp only [read,of_apply,pairing,dotProduct,Pi.mul_apply,frame]
  exact sum_congr rfl fun i _ => by ring

theorem preserves (z : V → ℝ) :
    (∀ y ∈ C.units, z*y ∈ C.units) ↔ ∀ u v, whole (C.read z u v) := by
  constructor
  · exact fun h u v => C.integral _ (C.member u) _ (h _ (C.member v))
  · intro h y hy
    apply (C.dual _).mpr
    intro u
    have hm : z*C.point u ∈ C.units := (C.dual _).mpr fun v => h v u
    have e : pairing C.p (C.point u) (z*y) = pairing C.p (z*C.point u) y := by
      simp only [pairing,dotProduct,Pi.mul_apply]
      exact sum_congr rfl fun i _ => by ring
    rw [e]
    exact C.integral _ hm _ hy

theorem multiplier_iff (z : V → ℝ) : C.multiplier z ↔ z ∈ spectrum C.frame := by
  unfold multiplier
  rw [C.preserves]
  change ((∀ u v, whole (C.read z u v)) ∧ C.read z C.a C.a = 0 ∧ C.read z C.b C.b = 0) ↔
    (∀ u, form C.frame z u u = 0) ∧ ∀ u v, whole (form C.frame z u v)
  rw [C.read_eq]
  constructor
  · rintro ⟨hi,ha,hb⟩
    refine ⟨fun u => ?_,hi⟩
    obtain ⟨t,_,_,ht⟩ := C.interpolate u
    have eq : form C.frame z u u =
        (1-t)*form C.frame z C.a C.a + t*form C.frame z C.b C.b := by
      rw [entry,entry,entry,Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [frame,of_apply]
      linear_combination C.p i ^ 2 * z i * ht i
    rw [eq,ha,hb,mul_zero,mul_zero,add_zero]
  · exact fun h => ⟨h.2,h.1 _,h.1 _⟩

omit [DecidableEq V] in
theorem mark_eq : C.mark = squaredSums C.frame := by
  funext i
  simp only [mark,squaredSums,frame,of_apply,← Finset.mul_sum,mul_pow]

def actions : AddSubgroup (V → ℝ) where
  carrier := {z | C.multiplier z}
  zero_mem' := (C.multiplier_iff 0).mpr (spectrum C.frame).zero_mem
  add_mem' := fun ha hb => (C.multiplier_iff _).mpr
    ((spectrum C.frame).add_mem ((C.multiplier_iff _).mp ha) ((C.multiplier_iff _).mp hb))
  neg_mem' := fun ha => (C.multiplier_iff _).mpr
    ((spectrum C.frame).neg_mem ((C.multiplier_iff _).mp ha))

def data : A57.Marked V where
  lattice := C.actions
  mark := C.mark
  integral := fun x hx => (geometry C.orthogonal).integral x ((C.multiplier_iff x).mp hx)
  support := by
    intro x hx
    rw [C.mark_eq]
    exact (geometry C.orthogonal).support x ((C.multiplier_iff x).mp hx)

theorem data_eq : C.data = geometry C.orthogonal := by
  apply marked_ext _ C.mark_eq
  exact AddSubgroup.ext fun z => C.multiplier_iff z

/-- No graph, frame, table of edges or mixing target in this selection. -/
def Keep (z : V → ℝ) : Prop := C.data.Built z ∧ C.distinctValues z

theorem keep_iff (z : V → ℝ) : C.Keep z ↔ Selects C.orthogonal z := by
  unfold Keep Selects
  rw [C.data_eq,collision_iff, and_iff_right C.shape]
  have he (u i j : V) : C.frame u i * C.frame u j = 0 ↔
      C.point u i * C.point u j = 0 := by
    simp only [frame,of_apply]
    rw [mul_mul_mul_comm,mul_eq_zero]
    simp [C.nz i,C.nz j]
  simp only [distinctValues,he]

theorem sound {z : V → ℝ} (h : C.Keep z) :
    ∃ G : SimpleGraph V, C.read z = G.adjMatrix ℝ ∧
      G.Connected ∧ (timeAverage G).rank = 2 := by
  have sel := (C.keep_iff z).mp h
  have ok := realizes sel (matrix_draw sel)
  exact ⟨draw sel,(C.read_eq z).trans (matrix_draw sel),ok.1,ok.2.1⟩

end RootCode
end A57.Order
end
