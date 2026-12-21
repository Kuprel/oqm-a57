import Witness.TensorAction

/-!
# Nested sets of labels and their successive divisors
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset JointLift
namespace Many
variable {r u g m n b t : ℕ}

variable {K : Type} [Fintype K] [DecidableEq K]

/-- The root coordinates are already known. One new coordinate enters at each position. -/
structure Route (G : Grid K) (r b : ℕ) where
  root : Finset K
  ix : Fin r ↪ K
  fresh : ∀ i, ix i ∉ root
  bits : Fin r → ℕ
  cap : ∀ j, bits j ≤ b
  enough : ∀ j, G.h (ix j) ≤ 2^(bits j)
  spread : ∀ i j, i < j → 8*2^(bits i) < G.h (ix j)

namespace Route
variable {G : Grid K} (R : Route G r b)

def dom (j : Fin r) := R.root ∪ (Iic j).image R.ix

def size (j : Fin r) := G.volume (R.dom j)

omit [Fintype K] in
theorem member (j : Fin r) : R.ix j ∈ R.dom j :=
  mem_union_right _ (mem_image_of_mem _ (mem_Iic.mpr le_rfl))

omit [Fintype K] in
theorem root_sub (j : Fin r) : R.root ⊆ R.dom j := subset_union_left

omit [Fintype K] in
theorem dom_sub {i j : Fin r} (h : i ≤ j) : R.dom i ⊆ R.dom j :=
  union_subset_union (Subset.refl _) (image_subset_image (Iic_subset_Iic.mpr h))

omit [Fintype K] in
theorem length (j : Fin r) : (R.dom j).card ≤ R.root.card + r := by
  refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
  rw [card_image_of_injective _ R.ix.injective,Fin.card_Iic]
  exact j.isLt

omit [Fintype K] in
theorem multiple (j : Fin r) : 256 ∣ R.size j := G.divides ⟨_,R.member j⟩

omit [Fintype K] in
theorem positive (j : Fin r) : 0 < R.size j := G.volume_pos _

theorem total (j : Fin r) : R.size j ∣ G.volume univ :=
  prod_dvd_prod_of_subset _ _ G.h (subset_univ _)

omit [Fintype K] in
theorem initial (j : Fin r) : G.volume R.root ∣ R.size j :=
  prod_dvd_prod_of_subset _ _ G.h (R.root_sub j)

omit [Fintype K] in
theorem more {i j : Fin r} (h : i < j) : R.ix j ∉ R.dom i := by
  intro he
  rcases mem_union.mp he with a|a
  · exact R.fresh j a
  · obtain ⟨k,hk,hk'⟩ := mem_image.mp a
    have := R.ix.injective hk'
    subst k
    exact h.not_ge (mem_Iic.mp hk)

omit [Fintype K] in
theorem next_size {i j k : Fin r} (h : i < j) (hj : j ≤ k) :
    R.size i * G.h (R.ix j) ∣ R.size k := by
  have hs : insert (R.ix j) (R.dom i) ⊆ R.dom k :=
    insert_subset (R.dom_sub hj (R.member j)) (R.dom_sub (h.le.trans hj))
  have hd := prod_dvd_prod_of_subset _ _ G.h hs
  rwa [prod_insert (R.more h),mul_comm] at hd

def Reserve : Prop :=
  ∀ i, ∃ q : ℕ, 2 ∣ q ∧ 8*2^(R.bits i) < q ∧ R.size i * q ∣ G.volume univ

theorem modulus (reserve : R.Reserve) (i : Fin r) :
    ∃ q : ℕ, 2 ∣ q ∧ 8*2^(R.bits i) < q ∧ R.size i * q ∣ G.volume univ ∧
      ∀ j, i < j → R.size i * q ∣ R.size j := by
  by_cases h : i.val + 1 < r
  · let k : Fin r := ⟨i.val+1,h⟩
    have hi : i < k := by exact Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)
    refine ⟨G.h (R.ix k),dvd_trans (by decide : 2 ∣ 256) (G.multiple _),R.spread i k hi,
      dvd_trans (R.next_size hi le_rfl) (R.total k),?_⟩
    intro j hj
    exact R.next_size hi (show k.val ≤ j.val from hj)
  · obtain ⟨q,hq,hs,ht⟩ := reserve i
    exact ⟨q,hq,hs,ht,fun j hj => by omega⟩

end Route

end Many
end A57.Witness
end
