import A57.Boundary.Classification

/-!
# The residue compatibility relation

A subset of a finite alphabet is allowed exactly when all of its
shift orbits are perpendicular, including each orbit to itself.
These are ordinary additive subgroups of the discriminant group.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Boundary.Data
open Matrix Finset A57.Order
open scoped Classical
variable {V : Type*} [Fintype V] (D : Data V)

theorem perp_comm {g h : D.Group} (a : D.Perp g h) : D.Perp h g :=
  fun x y hx hy => by rw [dotProduct_comm]; exact a y x hy hx

theorem perp_zero (h : D.Group) : D.Perp 0 h := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective D.base h
  rw [← D.reduce.map_zero]
  exact (D.perp_reduce 0 x).mpr ⟨0,by simp⟩

theorem perp_add {g h k : D.Group} (a : D.Perp g k) (b : D.Perp h k) :
    D.Perp (g+h) k := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective D.base g
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective D.base h
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective D.base k
  change D.Perp (D.reduce x + D.reduce y) (D.reduce z)
  rw [← map_add,D.perp_reduce,AddSubgroup.coe_add,add_dotProduct]
  exact whole_add (a x z rfl rfl) (b y z rfl rfl)

theorem perp_neg {g k : D.Group} (a : D.Perp g k) : D.Perp (-g) k := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective D.base g
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective D.base k
  change D.Perp (- D.reduce x) (D.reduce z)
  rw [← map_neg,D.perp_reduce,AddSubgroup.coe_neg,neg_dotProduct]
  exact whole_neg (a x z rfl rfl)

theorem perp_closure {S : Set D.Group} {k : D.Group}
    (a : ∀ g ∈ S, D.Perp g k) (g : D.Group) (hg : g ∈ AddSubgroup.closure S) :
    D.Perp g k := by
  induction hg using AddSubgroup.closure_induction with
  | mem g h => exact a g h
  | zero => exact D.perp_zero k
  | add _ _ _ _ h j => exact D.perp_add h j
  | neg _ _ h => exact D.perp_neg h

def Compatible (x y : D.Group) : Prop :=
  ∀ i j : ℕ, D.Perp (D.shift^[i] x) (D.shift^[j] y)

def Independent (S : Finset D.Group) : Prop :=
  D.walks ≤ D.dual ∧ ∀ x ∈ S, ∀ y ∈ S, D.Compatible x y

def orbits (S : Finset D.Group) : Set D.Group :=
  {g | ∃ x ∈ S, ∃ i : ℕ, g = D.shift^[i] x}

def generated (S : Finset D.Group) : AddSubgroup D.Group := AddSubgroup.closure (D.orbits S)

theorem generator {S : Finset D.Group} {x : D.Group} (hx : x ∈ S) : x ∈ D.generated S :=
  AddSubgroup.subset_closure ⟨x,hx,0,rfl⟩

theorem generate {S : Finset D.Group} (h : D.Independent S) : D.Admissible (D.generated S) := by
  refine ⟨h.1,?_,?_⟩
  · intro g hg
    change g ∈ AddSubgroup.closure _ at hg
    induction hg using AddSubgroup.closure_induction with
    | mem g hg =>
      obtain ⟨x,hx,i,rfl⟩ := hg
      exact AddSubgroup.subset_closure ⟨x,hx,i+1,(Function.iterate_succ_apply' _ _ _).symm⟩
    | zero => rw [map_zero]; exact (D.generated S).zero_mem
    | add _ _ _ _ a b => rw [map_add]; exact (D.generated S).add_mem a b
    | neg _ _ a => rw [map_neg]; exact (D.generated S).neg_mem a
  · intro g hg k hk
    refine D.perp_closure ?_ g hg
    rintro _ ⟨x,hx,i,rfl⟩
    apply D.perp_comm
    refine D.perp_closure ?_ k hk
    rintro _ ⟨y,hy,j,rfl⟩
    exact h.2 y hy x hx j i

theorem in_orbit {H : AddSubgroup D.Group} (h : D.Admissible H) {x : D.Group}
    (hx : x ∈ H) (i : ℕ) : D.shift^[i] x ∈ H := by
  induction i with
  | zero => exact hx
  | succ i ih => rw [Function.iterate_succ_apply']; exact h.stable _ ih

theorem independent_of_subset {H : AddSubgroup D.Group} (h : D.Admissible H)
    {S : Finset D.Group} (hs : ∀ x ∈ S, x ∈ H) : D.Independent S :=
  ⟨h.integral,fun x hx y hy i j => h.isotropic _ (D.in_orbit h (hs x hx) i)
    _ (D.in_orbit h (hs y hy) j)⟩

end A57.Boundary.Data
end
