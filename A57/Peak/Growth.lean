import A57.Peak.Spacing

/-!
# A sum with separated terms and odd divisors
-/
set_option autoImplicit false
noncomputable section
namespace A57.Peak
open Finset Matrix
open scoped Classical

variable {I : Type*} [DecidableEq I] (w : I → ℕ)

def Spaced (s : Finset I) := ∀ x ∈ s, ∀ y ∈ s, x ≠ y → w x ≤ w y → 2 * w x < w y

theorem small_sum (s : Finset I) (h : Spaced w s) (m : ℕ)
    (hp : 0 < m) (hle : ∀ x ∈ s, w x ≤ m) : ∑ x ∈ s, w x < 2*m := by
  induction s using Finset.strongInductionOn generalizing m with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hs
    · rw [sum_empty]
      omega
    obtain ⟨x,hx,hm⟩ := exists_max_image s w hs
    rw [← sum_erase_add s w hx]
    rcases (s.erase x).eq_empty_or_nonempty with he|hn
    · rw [he,sum_empty]
      have := hle x hx
      omega
    obtain ⟨y,hy,hy'⟩ := exists_max_image _ w hn
    have hsub := erase_subset x s
    have hsep : Spaced w (s.erase x) := fun a ha b hb => h a (hsub ha) b (hsub hb)
    have ht := h y (hsub hy) x hx (mem_erase.mp hy).1 (hm y (hsub hy))
    have hz := hle x hx
    by_cases ho : w y = 0
    · rw [sum_eq_zero (fun z h => Nat.eq_zero_of_le_zero ((hy' z h).trans_eq ho))]
      omega
    have hu := ih (s.erase x) (erase_ssubset hx) hsep (w y) (by omega) hy'
    omega

theorem unique_of_spaced (s : Finset I) (h : Spaced w s)
    (hp : ∀ x ∈ s, 0 < w x) (hd : ∀ x ∈ s, w x ∣ ∑ y ∈ s, w y)
    (a : I) (ha : a ∈ s) : ∑ y ∈ s, w y = w a := by
  obtain ⟨x,hx,hm⟩ := exists_max_image s w ⟨a,ha⟩
  have hu := small_sum w s h (w x) (hp x hx) hm
  have hl : w x ≤ ∑ y ∈ s, w y := single_le_sum (fun _ _ => Nat.zero_le _) hx
  have he : ∑ y ∈ s, w y = w x := by
    obtain ⟨q,hq⟩ := hd x hx
    by_cases hq' : 2 ≤ q
    · have := Nat.mul_le_mul_left (w x) hq'
      omega
    interval_cases q <;> simp_all
  by_cases hax : a = x
  · rwa [hax]
  have hl' : w a ≤ ∑ y ∈ s.erase x, w y :=
    single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hax,ha⟩)
  have := sum_erase_add s w hx
  have := hp a ha
  omega

end A57.Peak
end
