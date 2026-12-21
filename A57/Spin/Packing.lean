import A57.Spin.Patches

/-!
# Placing all masks disjointly and away from the origin
-/
set_option autoImplicit false
noncomputable section
namespace A57.Spin
open Finset Matrix
open scoped Classical

open A57.Witness A57.Witness.Double A57.Witness.Word
variable {l n m d g a b : ℕ}

variable {r : ℕ} {J : Type}

namespace Patch

def move (D : Patch n r) (w : Word n) : Patch n r where
  f x := D.f (add w x)
  valid _ := D.valid _
  size := by
    have hs : supp (fun x => D.f (add w x)) ⊆ (supp D.f).image (add w) := by
      intro x hx
      rw [mem_supp] at hx
      exact mem_image.mpr ⟨add w x,mem_supp.mpr hx,Word.cancel _ _⟩
    exact (card_le_card hs).trans (card_image_le.trans D.size)

theorem transform_move (D : Patch n r) (w q : Word n) :
    fourier (D.move w).f q = char q w * fourier D.f q := W_translate _ _ _

def signed (D : Patch n r) (s : ℤ) (hs : |s|=1) : Patch n r where
  f x := s*D.f x
  valid x := by rw [abs_mul,hs,one_mul]; exact D.valid x
  size := by
    apply le_trans _ D.size
    apply card_le_card
    intro x hx
    exact mem_supp.mpr (right_ne_zero_of_mul (mem_supp.mp hx))

theorem transform_signed (D : Patch n r) (s : ℤ) (hs : |s|=1) (q : Word n) :
    fourier (D.signed s hs).f q = s * fourier D.f q := W_smul _ _ _

theorem avoid (D : Patch n r) (s : Finset (Word n)) (h : s.card * 2^r < 2^n) :
    ∃ w, Disjoint s (supp (D.move w).f) := by
  let bad := (s ×ˢ supp D.f).image (fun p => add p.1 p.2)
  have hl : bad.card < (univ : Finset (Word n)).card := by
    rw [card_univ,Word.card]
    refine lt_of_le_of_lt (card_image_le.trans ?_) h
    rw [card_product]
    exact Nat.mul_le_mul_left _ D.size
  obtain ⟨w,_,hw⟩ := exists_mem_notMem_of_card_lt_card hl
  refine ⟨w,Finset.disjoint_left.mpr fun x hx hh => hw ?_⟩
  have he : add x (add w x) = w := by rw [Word.comm w,Word.cancel]
  rw [mem_supp] at hh
  exact mem_image.mpr ⟨(x,add w x),mem_product.mpr ⟨hx,mem_supp.mpr hh⟩,he⟩

variable (D : J → Patch n r)

def Good (w : J → Word n) (s : Finset J) : Prop :=
  (∀ i ∈ s, ((D i).move (w i)).f (zero _) = 0) ∧
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (supp ((D i).move (w i)).f) (supp ((D j).move (w j)).f)

theorem arrange (s : Finset J) (h : (1+s.card*2^r)*2^r < 2^n) :
    ∃ w, Good D w s := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => zero _,by simp [Good]⟩
  | @insert i s hi ih =>
    have hb : (1+s.card*2^r)*2^r < 2^n := by
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (card_le_card (subset_insert i s))) _)) h
    obtain ⟨w,hw,hp⟩ := ih hb
    let used := insert (zero n) (s.biUnion fun j => supp ((D j).move (w j)).f)
    have hu : used.card ≤ 1+s.card*2^r := by
      refine (card_insert_le _ _).trans ?_
      rw [add_comm]
      apply Nat.add_le_add_left
      apply card_biUnion_le.trans
      exact (sum_le_sum (fun j _ => ((D j).move (w j)).size)).trans (by simp)
    obtain ⟨v,hv⟩ := (D i).avoid used (lt_of_le_of_lt (Nat.mul_le_mul_right _ hu) hb)
    have hz : ((D i).move v).f (zero n) = 0 := by
      by_contra hn
      exact Finset.disjoint_left.mp hv (mem_insert_self _ _) (mem_supp.mpr hn)
    have hf (j) (hj : j ∈ s) :
        Disjoint (supp ((D j).move (w j)).f) (supp ((D i).move v).f) :=
      hv.mono_left (fun x hx => mem_insert_of_mem (mem_biUnion.mpr ⟨j,hj,hx⟩))
    refine ⟨Function.update w i v,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · simpa using hz
      · simpa [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)] using hw j hj
    · intro j hj k hk hne
      rcases mem_insert.mp hj with rfl|hjs <;> rcases mem_insert.mp hk with rfl|hks
      · exact (hne rfl).elim
      · simpa [Function.update_of_ne hne.symm] using (hf k hks).symm
      · simpa [Function.update_of_ne hne] using hf j hjs
      · simpa [Function.update_of_ne (ne_of_mem_of_not_mem hjs hi),
          Function.update_of_ne (ne_of_mem_of_not_mem hks hi)] using hp j hjs k hks hne

end Patch

end A57.Spin
end
