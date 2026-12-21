import A57.Boundary.Gluing
import A57.Boundary.Records

/-!
# Counting vertices before choosing a basis

A finite table assigns a multiplicity to each residue. A subgroup
is full when the sum of the multiplicities on it is the ambient
dimension. No edges, energy differences or graph tests enter this sum.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Boundary
open Matrix Finset
open scoped Classical
variable {V : Type*} [Fintype V]

namespace Data
variable (D : Data V)

def key (x : ↥D.pool) : D.Group :=
  D.reduce ⟨x.val,((D.mem_pool x.val).mp x.property).1⟩

def weight (g : D.Group) : ℕ := (univ.filter fun x : ↥D.pool => D.key x = g).card

def mass (H : AddSubgroup D.Group) : ℕ :=
  ∑ g ∈ (univ.image D.key).filter (· ∈ H), D.weight g

def survivors : Finset (AddSubgroup D.Group) :=
  D.finite_subgroups.toFinset.filter fun H => D.mass H = Fintype.card V

theorem survives (H : AddSubgroup D.Group) :
    H ∈ D.survivors ↔ D.Admissible H ∧ D.mass H = Fintype.card V := by
  simp [survivors]

theorem mass_card (H : AddSubgroup D.Group) :
    D.mass H = (univ.filter fun x : ↥D.pool => D.key x ∈ H).card := by
  let S := univ.filter fun x : ↥D.pool => D.key x ∈ H
  have image : S.image D.key = (univ.image D.key).filter (· ∈ H) := by
    ext g
    simp only [S,mem_image,mem_univ,mem_filter,true_and]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,rfl⟩,hx⟩
    · rintro ⟨⟨x,rfl⟩,hx⟩
      exact ⟨x,hx,rfl⟩
  unfold mass
  rw [← image]
  calc
    _ = ∑ g ∈ S.image D.key, (S.filter fun x => D.key x = g).card := by
      apply sum_congr rfl
      intro g hg
      have hm : g ∈ H := (mem_filter.mp (image ▸ hg)).2
      unfold weight
      congr 1
      ext x
      simp only [S,mem_filter,mem_univ,true_and]
      exact ⟨fun h => ⟨h.symm ▸ hm,h⟩,And.right⟩
    _ = S.card := card_eq_sum_card_image D.key S |>.symm

end Data

namespace Extension
variable {D : Data V} (E : Extension D)

theorem member_iff (x : ↥D.pool) : D.key x ∈ E.code ↔ x.val ∈ E.L := by
  let y : D.dual := ⟨x.val,((D.mem_pool _).mp x.property).1⟩
  change D.reduce y ∈ E.code ↔ y.val ∈ E.L
  rw [← D.lifted,E.lift_code]

theorem count : D.mass E.code = Nat.card ↥E.shell := by
  rw [D.mass_card]
  let S := univ.filter fun x : ↥D.pool => D.key x ∈ E.code
  let f : ↥S → ↥E.shell := fun x =>
    ⟨x.val.val, (E.member_iff _).mp (mem_filter.mp x.property).2,
      ((D.mem_pool _).mp x.val.property).2⟩
  have hi : Function.Injective f := by
    intro x y he
    exact Subtype.ext (Subtype.ext (congrArg (fun z : ↥E.shell => z.val) he))
  have hs : Function.Surjective f := by
    intro x
    let y : ↥D.pool := ⟨x.val,(D.mem_pool _).mpr ⟨E.in_dual x.property.1,x.property.2⟩⟩
    have hy : y ∈ S := mem_filter.mpr ⟨mem_univ _,(E.member_iff y).mpr x.property.1⟩
    exact ⟨⟨y,hy⟩,rfl⟩
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using
    Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)

theorem survives : E.code ∈ D.survivors ↔ E.Full := by
  rw [D.survives,E.count,and_iff_right E.admissible]
  rfl

end Extension

namespace Data
variable (D : Data V) (H : AddSubgroup D.Group)

theorem size_bound (h : D.Admissible H) : D.mass H ≤ Fintype.card V := by
  have hc : (D.glue H h).code = H := D.encode_lift H
  simpa only [← (D.glue H h).count,hc] using (D.glue H h).capacity

theorem labels (h : H ∈ D.survivors) :
    Nonempty (V ≃ ↥(D.glue H ((D.survives H).mp h).1).shell) := by
  rw [← Extension.full_iff,← Extension.survives]
  change D.encode (D.lift H) ∈ D.survivors
  rw [D.encode_lift]
  exact h

end Data
end A57.Boundary
end
