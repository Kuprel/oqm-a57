import A57.Signs.Costs

/-!
# Packing the weighted triangle of possible pairs
-/
set_option autoImplicit false
noncomputable section
namespace A57.Triple
open Finset Matrix
open scoped Classical

abbrev Tag := ℕ × ℕ

def shell (p : Tag) := p.1 + 2*p.2
def price (p : Tag) := 2*(2*p.1+1)^2 + 16*(2*p.2+1)^2

def tile (p : Tag) : Tag :=
  if p.1 % 2 = 0 then (p.1/2 + p.2, p.2) else (p.2, p.1/2 + p.2+1)

theorem tile_inj : Function.Injective tile := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simp only [tile] at h
  split at h <;> split at h <;> simp only [Prod.mk.injEq] at h ⊢ <;> omega

theorem packing (s : Finset Tag) (t : ℕ) (h : ∀ p ∈ s, shell p ≤ t) :
    4 * s.card ≤ (t+2)^2 := by
  let a := t/2+1
  let b := (t+1)/2+1
  have ht : s.image tile ⊆ (range a) ×ˢ (range b) := by
    intro x hx
    obtain ⟨⟨i,j⟩,hp,rfl⟩ := mem_image.mp hx
    have hm := h (i,j) hp
    simp only [shell] at hm
    simp only [mem_product,mem_range,tile,a,b]
    split <;> simp only <;> omega
  have hc := card_le_card ht
  rw [card_image_of_injective _ tile_inj,card_product,card_range,card_range] at hc
  have he : t+2 = a+b := by unfold a b; omega
  rw [he]
  zify at hc ⊢
  nlinarith [sq_nonneg ((a:ℤ)-b)]

theorem cheap {p : Tag} {k : ℕ} (hk : 4*k ≤ (shell p+2)^2) :
    16*k + 2 + (if k = 3 then 16 else 0) ≤ price p := by
  obtain ⟨i,j⟩ := p
  simp only [shell,price] at hk ⊢
  by_cases hs : i+2*j < 3
  · have hi : i ≤ 2 := by omega
    have hj : j ≤ 1 := by omega
    interval_cases i <;> interval_cases j <;> norm_num at * <;> split <;> omega
  have he : 4*(i+2*j+2)^2 + 2 ≤ 2*(2*i+1)^2 + 16*(2*j+1)^2 := by
    have h : 3 ≤ i+2*j := by omega
    zify at h ⊢
    nlinarith [sq_nonneg ((2*(i:ℤ)+1)-4*(2*j+1)),pow_le_pow_left₀ (by norm_num : (0:ℤ) ≤ 3) h 2]
  split
  · rename_i h
    subst k
    nlinarith
  · omega

def target (k : ℕ) := 8*k^2 + 10*k + (if 3 ≤ k then 16 else 0)

theorem packed (s : Finset Tag) : target s.card ≤ ∑ p ∈ s, price p := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hs
    · simp [target]
    obtain ⟨p,hp,hm⟩ := exists_max_image s shell hs
    have hc := cheap (packing s _ hm)
    have ht := ih _ (erase_ssubset hp)
    rw [← sum_erase_add s price hp]
    refine le_trans ?_ (Nat.add_le_add ht hc)
    rw [← card_erase_add_one hp]
    unfold target
    split_ifs <;> first | omega | nlinarith

end A57.Triple
end
