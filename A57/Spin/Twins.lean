import A57.Spin.Probes

/-!
# Two keys with fibers of size two
-/
set_option autoImplicit false
noncomputable section
namespace A57.Spin
open Finset Matrix
open scoped Classical

open A57.Witness A57.Witness.Double A57.Witness.Word
variable {l n m d g a b : ℕ}

variable {K : Type} [Fintype K]

structure Twins (K : Type) (g : ℕ) where
  word : Bool → K → Bits g
  orient : Bool → K → Bool
  mate : Bool → Equiv.Perm K
  same : ∀ a k, word a (mate a k) = word a k
  different : ∀ a k, orient a (mate a k) = !(orient a k)
  determine : ∀ x y, (∀ a, word a x = word a y) → x=y

def Twins.base (m : ℕ) (h : m*2 ≤ 2^g) : Twins (Fin m × Bool × Bool) g := by
  have hc : Fintype.card (Fin m × Bool) ≤ Fintype.card (Bits g) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,card_bits]; exact h
  let f := Classical.choice (Function.Embedding.nonempty_of_card_le hc)
  let take := fun (a : Bool) (x : Fin m × Bool × Bool) => if a then x.2.2 else x.2.1
  let swap := fun (a : Bool) (x : Fin m × Bool × Bool) =>
    if a then (x.1,!x.2.1,x.2.2) else (x.1,x.2.1,!x.2.2)
  have hs (a : Bool) : Function.Involutive (swap a) := by
    intro x
    cases a <;> simp [swap]
  refine ⟨fun a x => f (x.1,take a x),fun a x => take (!a) x,fun a => (hs a).toPerm,
    ?_,?_,?_⟩
  · intro a k
    change f ((swap a k).1,take a (swap a k)) = _
    cases a <;> simp [take,swap]
  · intro a k
    change take (!a) (swap a k) = _
    cases a <;> simp [take,swap]
  · rintro ⟨u,v,w⟩ ⟨x,y,z⟩ he
    have h₀ := f.injective (he false)
    have h₁ := f.injective (he true)
    simp [take] at h₀ h₁ ⊢
    exact ⟨h₀.1,h₀.2,h₁.2⟩

def Twins.cast {M : Type} (D : Twins M g) (e : K ≃ M) : Twins K g where
  word a k := D.word a (e k)
  orient a k := D.orient a (e k)
  mate a := e.trans ((D.mate a).trans e.symm)
  same a k := by simp [D.same]
  different a k := by simp [D.different]
  determine x y h := e.injective (D.determine _ _ h)

def twins (h4 : 4 ∣ Fintype.card K) (hb : Fintype.card K ≤ 2^g) : Twins K g := by
  let m := Fintype.card K / 4
  have h : m*2 ≤ 2^g := by unfold m; omega
  apply (Twins.base m h).cast
  refine Fintype.equivOfCardEq ?_
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  unfold m
  omega

theorem pm_not (a : Bool) : pm (!a) = -pm a := by cases a <;> decide

theorem Twins.vanish (D : Twins K g) (a : Bool) (f : K → ℤ)
    (h : ∀ k, f (D.mate a k) = -f k) : (∑ k, f k) = 0 := by
  have he := Equiv.sum_comp (D.mate a) f
  simp_rw [h,sum_neg_distrib] at he
  exact neg_eq_self.mp he

end A57.Spin
end
