import A57.Spin.Actual
import Witness.Independent

/-!
# Choosing distinct odd products for a fixed state count
-/
set_option autoImplicit false
noncomputable section
namespace A57.Spin
open Finset Matrix
open scoped Classical

open A57.Witness.Many
variable {t g l : ℕ}

namespace Counting

variable {u m s n f : ℕ}

def Sample (n a s : ℕ) : Prop :=
  ∃ S : Finset ℕ, 2^a ≤ S.card ∧ ∀ k ∈ S, k ≤ 2^n ∧ Achieved k s

theorem via_primes (hm : 3 ≤ m) (hu : 4 ≤ u) (hle : u ≤ m)
    (big : 2*m*(t+1) ≤ u*u) (bound : t*m+f ≤ n)
    (ha : ∀ d : Fin t → ℕ, (∀ i, Odd (d i)) → (∀ i, d i ≤ 2^m) →
      Achieved ((∏ i, d i)*2^f) s) : Sample n ((m-u)*t) s := by
  let Q := Fin (2^(m-u))
  let U := (primes (2^m)).erase 2
  obtain ⟨e⟩ : Nonempty (Fin t × Q ↪ ↥U) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
      exact plenty hm hu hle big)
  let p := e.trans (Function.Embedding.subtype (· ∈ U))
  have hn (z) : p z ≠ 2 := (mem_erase.mp (e z).property).1
  have hp (z) : Nat.Prime (p z) := (mem_filter.mp (mem_erase.mp (e z).property).2).2
  have hb (z) : p z ≤ 2^m := Nat.le_of_lt_succ
    (mem_range.mp (mem_filter.mp (mem_erase.mp (e z).property).2).1)
  let v := fun a : Fin t → Q => (∏ i, p (i,a i))*2^f
  refine ⟨univ.image v,?_,?_⟩
  · unfold v
    rw [card_image_of_injective _ (pick p hp hn (fun _ => f)),card_univ,Fintype.card_fun]
    simp only [Q,Fintype.card_fin,pow_mul,le_refl]
  · intro k hk
    obtain ⟨a,_,rfl⟩ := mem_image.mp hk
    refine ⟨?_,ha (fun i => p (i,a i)) (fun _ => (hp _).odd_of_ne_two (hn _)) (fun _ => hb _)⟩
    have h : (∏ i, p (i,a i)) ≤ ∏ _ : Fin t, 2^m :=
      prod_le_prod' (fun _ _ => hb _)
    apply (Nat.mul_le_mul_right _ h).trans
    rw [prod_const,card_univ,Fintype.card_fin,← pow_mul,← pow_add,mul_comm m]
    exact Nat.pow_le_pow_right (by decide) bound

end Counting

end A57.Spin
end
