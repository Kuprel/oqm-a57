import A57.Boundary.Residues

/-!
# Gluing the walk lattice

The tests use one endomorphism and a pairing on the finite quotient.
Every integral invariant extension is recovered by its subgroup.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Boundary
open Matrix Finset A57.Order
open scoped Classical
variable {V : Type*} [Fintype V]

namespace Data
variable (D : Data V)

def step : D.dual →+ D.dual where
  toFun x := ⟨D.z*x.val,D.dual_stable x.property⟩
  map_zero' := Subtype.ext (mul_zero _)
  map_add' _ _ := Subtype.ext (mul_add _ _ _)

def shift : D.Group →+ D.Group :=
  QuotientAddGroup.map D.base D.base D.step (fun _ hx => D.shift_mem hx)

theorem shift_reduce (x : D.dual) : D.shift (D.reduce x) = D.reduce (D.step x) := rfl

def Perp (u v : D.Group) : Prop :=
  ∀ x y : D.dual, D.reduce x = u → D.reduce y = v → whole (x.val ⬝ᵥ y.val)

theorem change {x y z : D.dual} (h : D.reduce z = D.reduce x)
    (hi : whole (x.val ⬝ᵥ y.val)) : whole (z.val ⬝ᵥ y.val) := by
  have he : D.reduce (z-x) = 0 := by rw [map_sub,h,sub_self]
  have hw : (z-x).val ∈ D.walks := (D.reduce_zero _).mp he
  have hr := whole_add (y.property _ hw) hi
  rw [← add_dotProduct,AddSubgroup.coe_sub,sub_add_cancel] at hr
  exact hr

theorem perp_reduce (x y : D.dual) :
    D.Perp (D.reduce x) (D.reduce y) ↔ whole (x.val ⬝ᵥ y.val) := by
  refine ⟨fun h => h _ _ rfl rfl,fun h u v hu hv => ?_⟩
  rw [dotProduct_comm]
  apply D.change hv
  rw [dotProduct_comm]
  exact D.change hu h

structure Admissible (H : AddSubgroup D.Group) : Prop where
  integral : D.walks ≤ D.dual
  stable : ∀ g ∈ H, D.shift g ∈ H
  isotropic : ∀ g ∈ H, ∀ k ∈ H, D.Perp g k

def lift (H : AddSubgroup D.Group) : AddSubgroup (V → ℝ) :=
  (H.comap D.reduce).map D.dual.subtype

def encode (M : AddSubgroup (V → ℝ)) : AddSubgroup D.Group :=
  (M.comap D.dual.subtype).map D.reduce

theorem lifted (H : AddSubgroup D.Group) (x : D.dual) :
    x.val ∈ D.lift H ↔ D.reduce x ∈ H := by
  constructor
  · rintro ⟨y,hy,he⟩
    have eq : y = x := Subtype.ext he
    subst y
    exact hy
  · exact fun h => ⟨x,h,rfl⟩

theorem lift_le (H : AddSubgroup D.Group) : D.lift H ≤ D.dual := by
  rintro _ ⟨x,_,rfl⟩
  exact x.property

theorem encode_lift (H : AddSubgroup D.Group) : D.encode (D.lift H) = H := by
  apply AddSubgroup.ext
  intro g
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective D.base g
  change D.reduce x ∈ _ ↔ D.reduce x ∈ _
  constructor
  · rintro ⟨y,hy,he⟩
    rw [← he]
    exact (D.lifted H y).mp hy
  · exact fun hx => ⟨x,(D.lifted H x).mpr hx,rfl⟩

theorem contains (H : AddSubgroup D.Group) (h : D.Admissible H) : D.walks ≤ D.lift H := by
  intro x hx
  let y : D.dual := ⟨x,h.integral hx⟩
  exact (D.lifted H y).mpr (by rw [(D.reduce_zero _).mpr hx]; exact H.zero_mem)

def glue (H : AddSubgroup D.Group) (h : D.Admissible H) : Extension D where
  L := D.lift H
  a_mem := D.contains H h (D.port_mem (some false))
  b_mem := D.contains H h (D.port_mem (some true))
  j_mem := D.contains H h (D.port_mem none)
  stable := by
    intro x hx
    let a : D.dual := ⟨x,D.lift_le H hx⟩
    exact (D.lifted H (D.step a)).mpr (h.stable _ ((D.lifted H a).mp hx))
  integral := by
    intro x hx y hy
    let a : D.dual := ⟨x,D.lift_le H hx⟩
    let b : D.dual := ⟨y,D.lift_le H hy⟩
    exact (D.perp_reduce a b).mp (h.isotropic _ ((D.lifted H a).mp hx) _
      ((D.lifted H b).mp hy))

theorem finite_subgroups : {H : AddSubgroup D.Group | D.Admissible H}.Finite := by
  by_cases h : D.walks ≤ D.dual
  · let _ := D.group_finite h
    exact Set.toFinite _
  · exact Set.finite_empty.subset fun H hH => (h hH.integral).elim

end Data

namespace Extension
variable {D : Data V} (E : Extension D)

def code : AddSubgroup D.Group := D.encode E.L

theorem admissible : D.Admissible E.code := by
  refine ⟨E.walk_integral,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨D.step x,E.stable x.val hx,rfl⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact (D.perp_reduce x y).mpr (E.integral _ hx _ hy)

theorem lift_code : D.lift E.code = E.L := by
  apply AddSubgroup.ext
  intro x
  constructor
  · intro hx
    let a : D.dual := ⟨x,D.lift_le E.code hx⟩
    obtain ⟨y,hy,he⟩ := (D.lifted E.code a).mp hx
    have hw : D.reduce (a-y) = 0 := by rw [map_sub,he,sub_self]
    have hm := E.L.add_mem (E.contains ((D.reduce_zero _).mp hw)) (show y.val ∈ E.L from hy)
    rw [AddSubgroup.coe_sub,sub_add_cancel] at hm
    exact hm
  · intro hx
    let a : D.dual := ⟨x,E.in_dual hx⟩
    exact (D.lifted E.code a).mpr ⟨a,hx,rfl⟩

theorem determined {E F : Extension D} (h : E.L = F.L) : E = F := by
  cases E
  cases F
  congr

theorem inverse : D.glue E.code E.admissible = E := determined E.lift_code

theorem code_injective : Function.Injective (code (D := D)) := by
  intro E F h
  apply determined
  rw [← E.lift_code,← F.lift_code,h]

instance finite (D : Data V) : Finite (Extension D) := by
  let _ := Set.finite_coe_iff.mpr D.finite_subgroups
  let f : Extension D → {H : AddSubgroup D.Group | D.Admissible H} :=
    fun E => ⟨E.code,E.admissible⟩
  exact Finite.of_injective f (fun _ _ h => code_injective (congrArg Subtype.val h))

end Extension
end A57.Boundary
end
