import A57.Boundary

/-!
# Lower bounds for odd squares attached to integer eigenvalues

An injective list of k absolute odd numbers costs at least the sum
of the first k odd squares. Two such lists have a common cubic bound.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Signs
open Matrix Finset A57.Order
open scoped Classical
variable {V : Type*}

def cost (t : ℝ) := (2*t+1)^2

def threshold (t : ℝ) := t*(4*t^2-1)

theorem odd_cost {t : ℝ} (h : whole t) : ∃ k : ℕ, cost t = cost k := by
  obtain ⟨z,rfl⟩ := h
  by_cases h : 0 ≤ z
  · exact ⟨z.toNat,by rw [← Int.cast_natCast,Int.toNat_of_nonneg h]⟩
  · refine ⟨(-z-1).toNat,?_⟩
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega : 0 ≤ -z-1)]
    push_cast
    unfold cost
    ring

theorem lower (s : Finset ℕ) : threshold s.card ≤ 3 * ∑ i ∈ s, cost i := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with hs|hs
    · simp [hs,threshold]
    obtain ⟨k,hk,hm⟩ := exists_max_image s id hs
    have hb : s.card ≤ k+1 := by
      rw [← card_range (k+1)]
      exact card_le_card fun j hj => mem_range.mpr (Nat.lt_succ_of_le (hm j hj))
    have h := ih _ (erase_ssubset hk)
    rw [← sum_erase_add _ _ hk]
    have he : (s.card : ℝ) = ((s.erase k).card : ℝ) + 1 := by
      exact_mod_cast (card_erase_add_one hk).symm
    rw [he]
    have hl : ((s.erase k).card : ℝ) ≤ k := by
      exact_mod_cast (show (s.erase k).card ≤ k by rw [card_erase_of_mem hk]; omega)
    unfold threshold cost at *
    nlinarith [sq_le_sq₀ (by positivity : (0 : ℝ) ≤ 2*((s.erase k).card : ℝ)+1)
      (by positivity : (0 : ℝ) ≤ 2*k+1) |>.mpr (by linarith)]

theorem one_list (s : Finset V) (a : V → ℝ)
    (hw : ∀ i ∈ s, whole (a i)) (hi : Set.InjOn (cost ∘ a) (s : Set V)) :
    threshold s.card ≤ 3 * ∑ i ∈ s, cost (a i) := by
  choose! f hf using fun i hi => odd_cost (hw i hi)
  have hc : Set.InjOn f (s : Set V) := by
    intro i hi' j hj h
    apply hi hi' hj
    simp only [Function.comp_apply,hf i hi',hf j hj,h]
  have h := lower (s.image f)
  rw [card_image_of_injOn hc,sum_image hc] at h
  exact h.trans_eq (congrArg (3 * ·) (sum_congr rfl fun i hi => (hf i hi).symm))

theorem two_lists (s : Finset V) (a : V → ℝ) (P : V → Prop)
    (hw : ∀ i ∈ s, whole (a i))
    (hi : ∀ i ∈ s, ∀ j ∈ s, cost (a i) = cost (a j) → (P i ↔ P j) → i = j) :
    (s.card : ℝ) * ((s.card : ℝ)^2-1) ≤ 3 * ∑ i ∈ s, cost (a i) := by
  have left := one_list (s.filter P) a (fun i h => hw i (mem_filter.mp h).1) (by
    intro i h j g e
    exact hi i (mem_filter.mp h).1 j (mem_filter.mp g).1 e
      (iff_of_true (mem_filter.mp h).2 (mem_filter.mp g).2))
  have right := one_list (s.filter fun i => ¬ P i) a
    (fun i h => hw i (mem_filter.mp h).1) (by
      intro i h j g e
      exact hi i (mem_filter.mp h).1 j (mem_filter.mp g).1 e
        (iff_of_false (mem_filter.mp h).2 (mem_filter.mp g).2))
  rw [← sum_filter_add_sum_filter_not s P,← card_filter_add_card_filter_not (s := s) P,
    Nat.cast_add,mul_add]
  refine le_trans ?_ (add_le_add left right)
  have h (x y : ℝ) (h : 0 ≤ x+y) : (x+y)*((x+y)^2-1) ≤ threshold x + threshold y := by
    unfold threshold
    nlinarith [mul_nonneg (sq_nonneg (x-y)) h]
  exact h _ _ (by positivity)

end A57.Signs
end
