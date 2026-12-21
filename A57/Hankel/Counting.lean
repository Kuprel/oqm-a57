import A57.Hankel.Recovery

/-!
# Counting from any nonsingular choice of pivots

A successful support admits n! labellings and the output map is a
bijection. Cancelling the factorial compares the two counts at a word.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Hankel
open Matrix Finset A57.Boundary
open scoped Classical Nat
variable {V : Type*} [Fintype V] [LinearOrder V]
  {w : Word V} {p : Pivots V}

theorem bijection (hd : (form w p false).det ≠ 0) :
    Set.BijOn (Choices.output (S := space w p) (w := w) (p := p))
      Set.univ (marked (decode w)) :=
  ⟨fun a _ => a.produces,Choices.injective.injOn,fun x hx => by
    obtain ⟨a,h⟩ := everything hd x hx
    exact ⟨a,Set.mem_univ _,h⟩⟩

theorem choices_card (S : Space V) (w : Word V) (p : Pivots V) :
    Nat.card (Choices S w p) = (S.hits w p).card * (Fintype.card V)! := by
  rw [Nat.card_eq_fintype_card]
  unfold Choices
  rw [Fintype.card_sigma]
  have he (U : ↥(S.hits w p)) :
      Fintype.card (V ≃ ↥(S.shell p U.val)) = (Fintype.card V)! := by
    have h : Fintype.card V = Fintype.card ↥(S.shell p U.val) := by
      rw [Fintype.card_coe]
      exact (Space.accepted.mp U.property).2.2.2.2.symm
    exact Fintype.card_equiv (Fintype.equivOfCardEq h)
  simp only [he,sum_const,card_univ,Fintype.card_coe,smul_eq_mul]

theorem labelled (hd : (form w p false).det ≠ 0) :
    Nat.card ↥(marked (decode w)) = count w p * (Fintype.card V)! := by
  rw [count,cached_eq,← choices_card]
  symm
  let f : Choices (space w p) w p → ↥(marked (decode w)) := fun a => ⟨a.output,a.produces⟩
  have hi : Function.Injective f := fun _ _ h => Choices.injective (congrArg Subtype.val h)
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨a,h⟩ := everything hd x x.property
    exact ⟨a,Subtype.ext h⟩
  exact Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)

theorem count_eq (hd : (form w p false).det ≠ 0) : count w p = Boundary.multiplicity w :=
  Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _) ((labelled hd).symm.trans
    (Boundary.labelled_count w))

theorem singular (hz : (form w p false).det = 0) : count w p = 0 := by
  have h : ¬ (space w p).Valid w p := fun hv => Space.det hv hz
  rw [count,cached_eq,Space.hits,if_neg h,card_empty]

end A57.Hankel
end
