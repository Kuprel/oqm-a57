import A57.Hankel.Labelling

/-!
# The labelled matrix with its marks recovers the support and the labelling

First recover the pivot walks X, then their inverse F. The set of
residues of these columns is the entire selected support.
-/
set_option autoImplicit false
namespace A57.Hankel
open Matrix Finset A57.Boundary SpectralMixing.Layers.Exact
variable {V : Type*} [Fintype V] [LinearOrder V]
  {S : Space V} {w : Word V} {p : Pivots V} {M X Y F H : Mat V} {q : Bool → V}

theorem inverse_eq (hl : H * X = 1) (hr : X * F = 1) : H = F := by
  calc
    _ = H * (X * F) := by rw [hr,Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc,hl,one_mul]

theorem Model.unique (D : Model S M q X F) (E : Model S M q Y H)
    (h : S.Valid w p) : F = H := by
  have hxy := (D.fixed h.shift h.anchored).trans (E.fixed h.shift h.anchored).symm
  exact inverse_eq D.left (by rw [hxy]; exact E.right)

namespace Choices

theorem shell (a : Choices S w p) : univ.image a.F.col = S.shell p a.1.val := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact a.mem i
  · intro hx
    obtain ⟨i,hi⟩ := a.2.surjective ⟨x,hx⟩
    exact mem_image.mpr ⟨i,mem_univ _,by rw [a.col,hi]⟩

theorem support (a : Choices S w p) : (univ.image a.F.col).image residue = a.1.val := by
  rw [a.shell,Space.support_eq a.used]

theorem unique {a b : Choices S w p} (h : a.F = b.F) : a = b := by
  have he : a.1 = b.1 := Subtype.ext (by rw [← a.support,← b.support,h])
  rcases a with ⟨U,e⟩
  rcases b with ⟨W,f⟩
  change U = W at he
  subst W
  have hef : e = f := by
    ext i j
    exact congrArg (fun A : Mat V => A j i) h
  rw [hef]

theorem injective : Function.Injective (output (S := S) (w := w) (p := p)) := by
  intro a b h
  obtain ⟨hm,hq⟩ := Prod.mk.inj h
  have eq := lift_injective hm
  have E := b.model
  rw [← eq,← hq] at E
  exact unique (a.model.unique E a.valid)

end Choices
end A57.Hankel
