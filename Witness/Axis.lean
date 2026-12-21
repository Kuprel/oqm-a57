import Witness.Grids

/-!
# Two long lists of factors and their common initial segment
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset JointLift
namespace Many
variable {r u g m n b t : ℕ}

abbrev Axis (r : ℕ) := Fin (2*r) ⊕ Bool × Fin r

namespace Axis

def main (r : ℕ) : Fin (2*r) ↪ Axis r := ⟨Sum.inl,fun _ _ h => Sum.inl.inj h⟩

def channel (r : ℕ) (s : Bool) : Fin r ↪ Axis r :=
  ⟨fun i => Sum.inr (s,i),fun _ _ h => (Prod.mk.inj (Sum.inr.inj h)).2⟩

def depth (i : Axis r) : ℕ :=
  match i with
  | .inl j => j.val
  | .inr (_,j) => j.val

theorem size (r : ℕ) : Fintype.card (Axis r) = 4*r := by
  simp only [Axis,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  omega

theorem bound (i : Axis r) : depth i < 2*r := by
  rcases i with j|⟨s,j⟩ <;> simp only [depth] <;> omega

theorem covered (i : Axis r) :
    (∃ j, main r j = i) ∨ (∃ j, channel r false j = i) ∨ (∃ j, channel r true j = i) := by
  rcases i with j|⟨s,j⟩
  · exact Or.inl ⟨j,rfl⟩
  · cases s
    · exact Or.inr (Or.inl ⟨j,rfl⟩)
    · exact Or.inr (Or.inr ⟨j,rfl⟩)

def start (hr : 12 ≤ r) : Fin (r+8) ↪ Axis r :=
  ⟨fun j => main r ⟨j.val,by omega⟩,fun _ _ h => Fin.ext (congrArg (@Fin.val (2*r)) ((main r).injective h))⟩

def root (hr : 12 ≤ r) := univ.image (start hr)

theorem length (hr : 12 ≤ r) : (root hr).card = r+8 := by
  rw [root,card_image_of_injective _ (start hr).injective,card_univ,Fintype.card_fin]

theorem early (hr : 12 ≤ r) (i : Axis r) (hi : i ∈ root hr) : ∃ j, main r j = i := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  exact ⟨⟨j.val,by omega⟩,rfl⟩

theorem fresh (hr : 12 ≤ r) (s : Bool) (j : Fin r) : channel r s j ∉ root hr := by
  intro h
  obtain ⟨k,hk⟩ := early hr _ h
  cases hk

end Axis

end Many
end A57.Witness
end
