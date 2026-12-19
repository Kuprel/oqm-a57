import A57.Saturation

/-!
# Generating root systems from the finite group

A pool is given before any labeling. Its rational coordinates are
specified by rational pairings with its generators. Impose closure under
products, the unit and the weight, and include every square root of every
profile in that algebra. Select a self-perpendicular subgroup. The
positive roots in its preimage, one from every line, receive the vertex
labels. This construction needs no proposed orthogonal basis.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Order
open Matrix Finset
open scoped Classical
variable {V : Type*} [Fintype V]

namespace Pool
variable (P : Pool V)

def rationalPart (x : V → ℝ) : Prop := ∀ y ∈ P.X, rat (pairing P.p y x)

structure Closed : Prop where
  one : P.rationalPart 1
  weight : P.rationalPart (P.p*P.p)
  mul : ∀ x ∈ P.X, ∀ y ∈ P.X, P.rationalPart (x*y)
  saturated : ∀ x, P.rationalPart x → (∃ y ∈ P.X, SameSquare x y) → x ∈ P.X

def Oriented (H : AddSubgroup P.Group) (i : V) : Set (V → ℝ) :=
  {x | x ∈ P.X ∧ x ∈ P.lift H ∧ 0 < x i}

theorem finite_oriented (H : AddSubgroup P.Group) (i : V) : (P.Oriented H i).Finite :=
  P.X.finite_toSet.subset (fun _ h => h.1)

end Pool

/-- The coordinates of each profile are squares. Every allowed profile
is attained, and the labeling only orders the positive roots in the lift. -/
structure Diagram (V : Type*) [Fintype V] where
  P : Pool V
  closed : P.Closed
  H : AddSubgroup P.Group
  perp : P.SelfDual H
  place : V
  label : V ≃ ↥(P.Oriented H place)
  full : ∀ x ∈ P.X, ∃ u, SameSquare x (label u).val
  a : V
  b : V
  pivot : ∀ i, (label a).val i = 1 ∨ ((label a).val i = 0 ∧ (label b).val i = 1)
  varies : ∃ i, ((label a).val i)^2 ≠ ((label b).val i)^2
  level : ∀ u, ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧ ∀ i,
    ((label u).val i)^2 = (1-(t:ℝ))*((label a).val i)^2 + (t:ℝ)*((label b).val i)^2

namespace Diagram
variable (E : Diagram V)

def code : RootCode V where
  p := E.P.p
  nz := E.P.nz
  units := E.P.lift E.H
  integral := E.P.integral E.perp
  point := fun u => (E.label u).val
  member := fun u => (E.label u).property.2.1
  unit := fun u => E.P.unit _ (E.label u).property.1
  distinct := fun _ _ h => E.label.injective (Subtype.ext h)
  orient := ⟨E.place,fun u => (E.label u).property.2.2⟩
  a := E.a
  b := E.b
  pivot := E.pivot
  varies := E.varies
  interpolate := by
    intro u
    obtain ⟨t,ha,hb,ht⟩ := E.level u
    exact ⟨t,by exact_mod_cast ha,by exact_mod_cast hb,ht⟩

theorem point_mem (u : V) : E.code.point u ∈ E.P.X := (E.label u).property.1

variable [DecidableEq V]

theorem span (x : V → ℝ) : E.code.RationalSpan x ↔ E.P.rationalPart x := by
  constructor
  · intro h y hy
    exact E.code.rat_pair ((E.code.span_iff y).mpr fun u =>
      E.P.rational _ (E.point_mem u) y hy) h
  · exact fun h => (E.code.span_iff x).mpr fun u => h _ (E.point_mem u)

theorem arithmetic : E.code.Arithmetic := by
  refine ⟨E.level,fun u v => ?_,(E.span _).mpr E.closed.one,(E.span _).mpr E.closed.weight⟩
  exact (E.span _).mpr (E.closed.mul _ (E.point_mem u) _ (E.point_mem v))

theorem pool_eq : E.code.pool = E.P := by
  have he : E.code.pool.X = E.P.X := by
    ext x
    rw [E.code.in_pool,E.span]
    constructor
    · rintro ⟨hx,u,hu⟩
      exact E.closed.saturated x hx ⟨_,E.point_mem u,hu⟩
    · exact fun hx => ⟨fun y hy => E.P.rational _ hy _ hx, E.full x hx⟩
  have hp : E.code.pool.p = E.P.p := rfl
  generalize E.code.pool = A at he hp ⊢
  generalize E.P = B at he hp ⊢
  cases A
  cases B
  simp only at he hp
  subst_vars
  rfl

end Diagram

namespace RootCode
variable [DecidableEq V] (C : RootCode V)

theorem pool_span (x : V → ℝ) : C.pool.rationalPart x ↔ C.RationalSpan x := by
  constructor
  · exact fun h => (C.span_iff x).mpr fun u => h _ (C.member_pool u)
  · exact fun h y hy => C.rat_pair ((C.in_pool _).mp hy).1 h

theorem closed_pool {z : V → ℝ} (h : C.Keep z) : C.pool.Closed := by
  have ht := arithmetic h
  refine ⟨(C.pool_span _).mpr ht.one,(C.pool_span _).mpr ht.weight,?_,?_⟩
  · exact fun x hx y hy => (C.pool_span _).mpr
      (rational_products h ((C.in_pool _).mp hx).1 ((C.in_pool _).mp hy).1)
  · rintro x hx ⟨y,hy,he⟩
    obtain ⟨_,u,hu⟩ := (C.in_pool _).mp hy
    exact (C.in_pool x).mpr ⟨(C.pool_span _).mp hx,u,fun i => (he i).trans (hu i)⟩

def labels (i : V) (hi : ∀ u, 0 < C.point u i) : V ≃ ↥(C.pool.Oriented C.subgroup i) :=
  Equiv.ofBijective
    (fun u => ⟨C.point u,C.member_pool u,by rw [C.lift_eq]; exact C.member u,hi u⟩)
    ⟨fun _ _ h => C.distinct (congrArg Subtype.val h), by
      rintro ⟨x,hx,hy,hp⟩
      rw [C.lift_eq] at hy
      obtain ⟨u,hu|hu⟩ := C.norm_one hy (C.pool.unit _ hx)
      · exact ⟨u,Subtype.ext hu.symm⟩
      · rw [hu,Pi.neg_apply] at hp
        linarith [hi u]⟩

def recover {z : V → ℝ} (h : C.Keep z) (i : V) (hi : ∀ u, 0 < C.point u i) : Diagram V where
  P := C.pool
  closed := C.closed_pool h
  H := C.subgroup
  perp := C.subgroup_good
  place := i
  label := C.labels i hi
  full := fun x hx => ((C.in_pool x).mp hx).2
  a := C.a
  b := C.b
  pivot := C.pivot
  varies := C.varies
  level := (arithmetic h).levels

theorem recovered {z : V → ℝ} (h : C.Keep z) (i : V) (hi : ∀ u, 0 < C.point u i) :
    (C.recover h i hi).code = C := by
  apply determined <;> rfl

end RootCode
end A57.Order
end
