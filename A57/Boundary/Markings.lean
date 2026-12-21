import A57.Boundary.Unmarked

/-!
# The number of admissible markings of a labelled graph

All marks on the same end have identical rows. An admissible ordered
pair consists of one vertex from each of the two classes in either order.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Boundary
open Matrix Finset SpectralMixing
open scoped Classical
variable {V : Type*}

abbrev Markings (B : Matrix V V ℝ) := {p : Bool → V // Endpoints B p}

namespace Endpoints
variable {B : Matrix V V ℝ} {p q : Bool → V}

theorem swap (hp : Endpoints B p) : Endpoints B (fun b => p (!b)) := by
  refine ⟨Ne.symm hp.1,fun u => ?_⟩
  obtain ⟨t,hl,hr,h⟩ := hp.2 u
  refine ⟨1-t,sub_nonneg.mpr hr,sub_le_self _ hl,fun v => ?_⟩
  rw [h]
  simp only [Bool.not_false,Bool.not_true]
  ring

theorem same (hp : Endpoints B p) (h₀ : B.row (q false) = B.row (p false))
    (h₁ : B.row (q true) = B.row (p true)) : Endpoints B q := by
  refine ⟨by rw [h₀,h₁]; exact hp.1,fun u => ?_⟩
  obtain ⟨t,hl,hr,h⟩ := hp.2 u
  refine ⟨t,hl,hr,fun v => ?_⟩
  change B u v = (1-t)*B.row (q false) v + t*B.row (q true) v
  rw [h₀,h₁]
  exact h v

theorem first (hp : Endpoints B p) (hq : Endpoints B q) :
    B.row (q false) = B.row (p false) ∨ B.row (q true) = B.row (p false) := by
  obtain ⟨a,ha,_,ea⟩ := hp.2 (q false)
  obtain ⟨b,hb,_,eb⟩ := hp.2 (q true)
  obtain ⟨t,hl,hr,ht⟩ := hq.2 (p false)
  have hz : (1-t)*a+t*b = 0 := by
    by_contra hn
    apply hp.1
    funext v
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show ((1-t)*a+t*b)*(B (p false) v-B (p true) v) = 0 from ?_)).resolve_left hn
    have h := ht v
    rw [ea,eb] at h
    linarith only [h]
  rcases lt_or_eq_of_le hr with h|h
  · have a0 : a = 0 := by
      by_contra hn
      exact (ne_of_gt (add_pos_of_pos_of_nonneg
        (mul_pos (sub_pos.mpr h) (lt_of_le_of_ne ha (Ne.symm hn))) (mul_nonneg hl hb))) hz
    left
    funext v
    simpa [a0,Matrix.row] using ea v
  · have b0 : b = 0 := by simpa [h] using hz
    right
    funext v
    simpa [b0,Matrix.row] using eb v

theorem either_order (hp : Endpoints B p) (hq : Endpoints B q) :
    (B.row (q false) = B.row (p false) ∧ B.row (q true) = B.row (p true)) ∨
    (B.row (q true) = B.row (p false) ∧ B.row (q false) = B.row (p true)) := by
  rcases hp.first hq with e|e <;> rcases hp.swap.first hq with f|f
  · exact (hp.1 (e.symm.trans f)).elim
  · exact Or.inl ⟨e,f⟩
  · exact Or.inr ⟨e,f⟩
  · exact (hp.1 (e.symm.trans f)).elim

abbrev Matches (B : Matrix V V ℝ) (u : V) := {v : V // B.row v = B.row u}

theorem cardinal (hp : Endpoints B p) :
    Nat.card (Markings B) =
      2 * Nat.card (Matches B (p false)) * Nat.card (Matches B (p true)) := by
  let X := Matches B (p false)
  let Y := Matches B (p true)
  let pair := fun (x : X) (y : Y) (b : Bool) => if b then y.val else x.val
  have ok (x : X) (y : Y) : Endpoints B (pair x y) := hp.same x.property y.property
  let f : Bool × X × Y → Markings B
    | (false,x,y) => ⟨pair x y,ok x y⟩
    | (true,x,y) => ⟨fun b => pair x y (!b),(ok x y).swap⟩
  have dis (x : X) (y : Y) : x.val ≠ y.val := fun h =>
    hp.1 (x.property.symm.trans ((congrArg B.row h).trans y.property))
  have hi : Function.Injective f := by
    rintro ⟨b,x,y⟩ ⟨c,u,v⟩ h
    have h₀ := congrFun (congrArg Subtype.val h) false
    have h₁ := congrFun (congrArg Subtype.val h) true
    cases b <;> cases c <;> simp only [f,pair,Bool.not_false,Bool.not_true,↓reduceIte,
      Bool.false_eq_true] at h₀ h₁
    · exact Prod.ext rfl (Prod.ext (Subtype.ext h₀) (Subtype.ext h₁))
    · exact (dis x v h₀).elim
    · exact (dis x v h₁).elim
    · exact Prod.ext rfl (Prod.ext (Subtype.ext h₁) (Subtype.ext h₀))
  have hs : Function.Surjective f := by
    rintro ⟨r,hr⟩
    rcases hp.either_order hr with ⟨hx,hy⟩|⟨hx,hy⟩
    · exact ⟨(false,⟨_,hx⟩,⟨_,hy⟩),Subtype.ext (funext fun b => by cases b <;> rfl)⟩
    · exact ⟨(true,⟨_,hx⟩,⟨_,hy⟩),Subtype.ext (funext fun b => by cases b <;> rfl)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩),Nat.card_prod,Nat.card_prod,
    show Nat.card Bool = 2 by simp [Nat.card_eq_fintype_card],mul_assoc]

end Endpoints
end A57.Boundary
end
