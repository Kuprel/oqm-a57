import Witness.TraceDigits

/-!
# Binary entries of the two-copy graph

The trace contribution on the inactive set is zero or two. On each
active cylinder a single sign fixes the diagonal difference and the
cross edge.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset
namespace Double
variable {r c : ℕ}

namespace Design
variable (B : Design r c)

def diff (x : Site r c) := primary x + B.secondary x
def total (x : Site r c) := B.common x + |B.diff x|
def cross (x : Site r c) := |B.diff x| - primary x + B.secondary x

include B in
theorem main_location {x : Site r c} (h : primary x ≠ 0) :
    x.2 = face c (leadingBit (leading 2 x.1.1.2)) ∧ |primary x| = 1 := by
  rw [← abs_ne_zero,B.main_abs] at h
  rw [B.main_abs]
  unfold pulse at *
  split <;> simp_all

theorem split_values (x : Site r c) :
    ((B.common x = 0 ∨ B.common x = 2) ∧ primary x = 0 ∧ B.secondary x = 0) ∨
    (B.common x = 0 ∧ |primary x| = 1 ∧ B.secondary x = 0) ∨
    (B.common x = 0 ∧ primary x = 0 ∧ |B.secondary x| = 1) := by
  by_cases h : B.secondary x ≠ 0
  · obtain ⟨i,l,hi⟩ := B.term_exists h
    obtain ⟨hp,ha⟩ := B.located hi
    refine Or.inr (Or.inr ⟨?_,?_,(B.secondary_ok x).resolve_left (abs_ne_zero.mpr h)⟩)
    · by_contra hc
      rcases (B.common_support x hc).2 with he|⟨k,hk,hz⟩
      · exact B.header_ne l (hp.symm.trans he)
      · rw [hz] at ha
        exact B.outside_point l k ha (hp.symm.trans hk)
    · by_contra hd
      exact B.outside_main l _ ha (hp.symm.trans (B.main_location hd).1)
  push Not at h
  by_cases hd : primary x ≠ 0
  · obtain ⟨hp,ha⟩ := B.main_location hd
    refine Or.inr (Or.inl ⟨?_,ha,h⟩)
    by_contra hc
    rcases (B.common_support x hc).2 with he|⟨k,hk,hz⟩
    · exact B.main_ne _ (hp.symm.trans he)
    · rw [hz] at hp
      exact (B.point_ne k).2 (hk.symm.trans hp)
  push Not at hd
  exact Or.inl ⟨or_iff_not_imp_left.mpr (fun hc => (B.common_support x hc).1),hd,h⟩

theorem abs_diff (x : Site r c) :
    |B.diff x| = |primary x| + |B.secondary x| := by
  unfold diff
  rcases B.split_values x with ⟨_,h,_⟩|⟨_,_,h⟩|⟨_,h,_⟩ <;> simp [h]

theorem binary (x : Site r c) :
    (B.total x - B.diff x = 0 ∨ B.total x - B.diff x = 2) ∧
    (B.total x + B.diff x = 0 ∨ B.total x + B.diff x = 2) ∧
    (B.cross x = 0 ∨ B.cross x = 2) := by
  unfold total cross diff
  rcases B.split_values x with ⟨hc,hs,ho⟩|⟨hc,hs,ho⟩|⟨hc,hs,ho⟩
  · rcases hc with h|h <;> rw [h,hs,ho] <;> decide
  · rcases unit_cases hs with h|h <;> rw [hc,h,ho] <;> decide
  · rcases unit_cases ho with h|h <;> rw [hc,hs,h] <;> decide

theorem origin : B.total (orig _) = 0 ∧ B.diff (orig _) = 0 := by
  have h : (orig (Site r c)).2 = zero _ := by simp only [Site,orig_prod,orig_word]
  have h1 : primary (orig (Site r c)) = 0 := by
    by_contra hn
    exact B.main_ne _ ((B.main_location hn).1.symm.trans h)
  have h2 : B.secondary (orig _) = 0 := by
    by_contra hn
    obtain ⟨i,l,hi⟩ := B.term_exists hn
    exact B.header_ne l ((B.located hi).1.symm.trans h)
  rw [total,common_origin,diff,h1,h2]
  decide

end Design

end Double
end A57.Witness
end
