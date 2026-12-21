import A57.Boundary.Markings

/-!
# Reading endpoint multiplicities from the shell

The weight of a labelled marked object is the reciprocal of its
number of permitted markings. All markings of one graph total one.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Boundary
open Matrix Finset SpectralMixing
open scoped Classical
variable {V : Type*} [Fintype V]

namespace Extension
variable {D : Data V} (E : Extension D)

abbrev band (b : Bool) := {x : ↥E.shell // ∀ i, (x.val i)^2 = (D.mark b i)^2}

def size (b : Bool) : ℕ := Nat.card (E.band b)

def factor : ℚ := ((2 * E.size false * E.size true : ℕ) : ℚ)⁻¹

theorem positive (b : Bool) : 0 < E.size b := by
  let x := if b then E.right else E.left
  have hx : Nonempty (E.band b) := by
    refine ⟨x,fun i => ?_⟩
    cases b <;> rfl
  exact Nat.card_pos

variable [DecidableEq V] (e : V ≃ ↥E.shell) [DecidableRel (E.graph e).Adj]

theorem size_eq (b : Bool) :
    Nat.card (Endpoints.Matches (timeAverage (E.graph e)) (E.label e b)) = E.size b := by
  apply Nat.card_congr
  apply Equiv.subtypeEquiv e
  intro v
  rw [timeAverage_eq,averageMixing,Modes.mixing_independent _ (E.modes e)]
  simpa [funext_iff,Matrix.row,modes,frame,E.at_label] using
    feature_line _ (E.split e) (E.label e b) (E.label e b) v 0

theorem markings :
    Nat.card (Markings (timeAverage (E.graph e))) = 2 * E.size false * E.size true := by
  rw [(E.marked e).cardinal,E.size_eq e,E.size_eq e]

end Extension

namespace Labelled

abbrev Object (V : Type*) [Fintype V] [DecidableEq V] :=
  (G : Layers.Target V) × Markings (timeAverage G.val)

variable [DecidableEq V]

def pair (x : Object V) : Pair V := (x.1.val.adjMatrix ℝ,x.2.val)

def weight (x : Object V) : ℚ := (Nat.card (Markings (timeAverage x.1.val)) : ℚ)⁻¹

theorem pair_injective : Function.Injective (pair (V := V)) := by
  rintro ⟨G,p⟩ ⟨H,q⟩ h
  obtain ⟨hM,hp⟩ := Prod.mk.inj h
  have eq : G = H := by
    apply Subtype.ext
    ext u v
    rw [Views.edge,Views.edge H.val,hM]
  subst H
  rw [show p = q from Subtype.ext hp]

theorem marked_exists (G : Layers.Target V) :
    Nonempty (Markings (timeAverage G.val)) := by
  obtain ⟨D,_,H,e,h⟩ := outputs G
  rw [← h]
  exact ⟨_,(D.extension H).marked e⟩

theorem total (V : Type*) [Fintype V] [DecidableEq V] :
    ∑ x : Object V, weight x = (Nat.card (Layers.Target V) : ℚ) := by
  rw [Fintype.sum_sigma]
  have eval (G : Layers.Target V) :
      ∑ p : Markings (timeAverage G.val), weight ⟨G,p⟩ = 1 := by
    let _ := marked_exists G
    have h : (Fintype.card (Markings (timeAverage G.val)) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_pos.ne')
    change ∑ _p : Markings (timeAverage G.val),
      (Nat.card (Markings (timeAverage G.val)) : ℚ)⁻¹ = 1
    rw [sum_const,card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card,mul_inv_cancel₀ h]
  simp only [eval,sum_const,card_univ,nsmul_eq_mul,mul_one,Nat.card_eq_fintype_card]

end Labelled
end A57.Boundary
end
