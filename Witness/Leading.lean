import Witness.Presence

/-!
# Short words in a common array of signed digits
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset JointLift
namespace Many
variable {r u g m n b t : ℕ}

open Tiles

theorem widen (h : t ≤ b) :
    ∃ e : Word t ↪ Word b,
      ∀ z u, |fourier (portion (e z)) u| ≤ 4*2^t := by
  induction b,h using Nat.le_induction with
  | base => exact ⟨Function.Embedding.refl _,fun z u => magnitude u z⟩
  | succ b _ ih =>
    obtain ⟨e,he⟩ := ih
    refine ⟨⟨fun x => bit false (e x), fun _ _ h => e.injective (Word.bit.inj h).2⟩,?_⟩
    intro z u
    change Word (span b+1+1) at u
    cases u
    rename_i a u
    cases u
    rename_i d u
    change |fourier (stack (pad (portion (e z))) (pad (fun _ => 0))) (bit a (bit d u))| ≤ _
    rw [stack_sum,pad_sum,pad_sum,null_sum,mul_zero,add_zero]
    exact he z u

lemma odd_reading (u : Word (span b)) (z : Word b) :
    ¬2 ∣ |fourier (portion z) u| := by
  obtain ⟨A,hA,_,he⟩ := presence u
  rw [he,abs_eq_max_neg]
  have := hA.odd z z
  omega

theorem wordbook (h : t ≤ b) (ha : n ≤ 2^t) :
    ∃ e : Fin n ↪ Word b, ∀ z u, |fourier (portion (e z)) u| ≤ 4*2^t := by
  obtain ⟨e,he⟩ := widen h
  obtain ⟨f⟩ : Nonempty (Fin n ↪ Word t) :=
    Function.Embedding.nonempty_of_card_le (by simpa using ha)
  exact ⟨f.trans e,fun z => he _⟩

end Many
end A57.Witness
end
