import A57.Discriminant

/-!
# Self-perpendicular subgroups

Orthogonality of two classes means their pairing vanishes modulo the
integers. This is independent of the representatives and nonsingular.
The subgroup condition involves only the finite group.
-/

set_option autoImplicit false
noncomputable section
namespace A57.Order.Pool
open Matrix Finset
open scoped Classical
variable {V : Type*} [Fintype V] (P : Pool V)

def Perp (a b : P.Group) : Prop :=
  ∀ x y : P.R, P.residue x = a → P.residue y = b → whole (pairing P.p x y)

theorem change {x y z : P.R} (hz : P.residue z = P.residue x)
    (h : whole (pairing P.p x y)) : whole (pairing P.p z y) := by
  have hr : P.residue (z-x) = 0 := by rw [map_sub,hz,sub_self]
  have e := whole_add ((P.residue_zero _).mp hr y y.property) h
  rw [← pairing_add,AddSubgroup.coe_sub,sub_add_cancel] at e
  exact e

theorem perp_iff (x y : P.R) :
    P.Perp (P.residue x) (P.residue y) ↔ whole (pairing P.p x y) := by
  refine ⟨fun h => h _ _ rfl rfl,fun h z w hz hw => ?_⟩
  rw [pairing_comm]
  apply P.change hw
  rw [pairing_comm]
  exact P.change hz h

theorem nonsingular (a : P.Group) : (∀ b, P.Perp a b) ↔ a = 0 := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective P.radical a
  change (∀ b, P.Perp (P.residue x) b) ↔ P.residue x = 0
  rw [P.residue_zero]
  constructor
  · exact fun h y hy => (P.perp_iff x ⟨y,hy⟩).mp (h _)
  · intro h b
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective P.radical b
    exact (P.perp_iff x y).mpr (h y y.property)

def SelfDual (H : AddSubgroup P.Group) : Prop :=
  ∀ a : P.Group, a ∈ H ↔ ∀ b ∈ H, P.Perp a b

def lift (H : AddSubgroup P.Group) : AddSubgroup (V → ℝ) :=
  (H.comap P.residue).map P.R.subtype

theorem mem_lift (H : AddSubgroup P.Group) (x : P.R) :
    (x:V → ℝ) ∈ P.lift H ↔ P.residue x ∈ H := by
  constructor
  · rintro ⟨y,hy,he⟩
    have eq : y = x := Subtype.ext he
    subst y
    exact hy
  · exact fun h => ⟨x,h,rfl⟩

theorem lift_le (H : AddSubgroup P.Group) : P.lift H ≤ P.R := by
  rintro _ ⟨x,_,rfl⟩
  exact x.property

theorem dual_lift (H : AddSubgroup P.Group) (hh : P.SelfDual H) (x : P.R) :
    (x:V → ℝ) ∈ P.lift H ↔
       ∀ y ∈ P.lift H, whole (pairing P.p x y) := by
  rw [P.mem_lift,hh]
  constructor
  · rintro h y hy
    let t : P.R := ⟨y,P.lift_le H hy⟩
    exact (P.perp_iff x t).mp (h _ ((P.mem_lift H t).mp hy))
  · intro h b hb
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective P.radical b
    exact (P.perp_iff x y).mpr (h y ((P.mem_lift H y).mpr hb))

theorem integral {H : AddSubgroup P.Group} (hh : P.SelfDual H) :
    integralOn P.p (P.lift H) := by
  intro x hx
  exact (P.dual_lift H hh ⟨x,P.lift_le H hx⟩).mp hx

/-- Recover the subgroup by taking residues. -/
def encode (M : AddSubgroup (V → ℝ)) : AddSubgroup P.Group :=
  (M.addSubgroupOf P.R).map P.residue

theorem lift_encode (M : AddSubgroup (V → ℝ)) (hm : M ≤ P.R)
    (hs : ∀ x, x ∈ M ↔ ∀ y ∈ M, whole (pairing P.p x y)) :
    P.lift (P.encode M) = M := by
  apply AddSubgroup.ext
  intro x
  constructor
  · intro h
    let t : P.R := ⟨x,P.lift_le _ h⟩
    obtain ⟨u,hu,he⟩ := (P.mem_lift _ t).mp h
    apply (hs _).mpr
    intro y hy
    have hv : (u : V → ℝ) ∈ M := hu
    exact P.change (y := ⟨y,hm hy⟩) he.symm ((hs u).mp hv y hy)
  · intro h
    let t : P.R := ⟨x,hm h⟩
    exact (P.mem_lift _ t).mpr ⟨t,h,rfl⟩

theorem selfdual_encode (M : AddSubgroup (V → ℝ)) (hm : M ≤ P.R)
    (hs : ∀ x, x ∈ M ↔ ∀ y ∈ M, whole (pairing P.p x y)) :
    P.SelfDual (P.encode M) := by
  intro a
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective P.radical a
  have he (y : P.R) : P.residue y ∈ P.encode M ↔ (y:V → ℝ) ∈ M := by
    rw [← P.mem_lift,P.lift_encode M hm hs]
  change P.residue x ∈ _ ↔ ∀ b ∈ _, P.Perp (P.residue x) b
  rw [he,hs x]
  constructor
  · intro h b hb
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective P.radical b
    exact (P.perp_iff x y).mpr (h y ((he y).mp hb))
  · intro h y hy
    let t : P.R := ⟨y,hm hy⟩
    exact (P.perp_iff x t).mp (h _ ((he t).mpr hy))

theorem encode_lift (H : AddSubgroup P.Group) :
    P.encode (P.lift H) = H := by
  apply AddSubgroup.ext
  intro a
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective P.radical a
  constructor
  · rintro ⟨y,hy,he⟩
    rw [← he]
    exact (P.mem_lift H y).mp hy
  · exact fun hx => ⟨x,(P.mem_lift H x).mpr hx,rfl⟩

end A57.Order.Pool
end
