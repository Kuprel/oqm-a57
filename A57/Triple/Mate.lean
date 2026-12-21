import A57.Triple.Factors

/-!
# The involution pairing nonintegral eigenvalues
-/
set_option autoImplicit false
noncomputable section
namespace A57.Triple
open Finset Matrix
open scoped Classical

open SpectralMixing A57.Order A57.Order.RootCode A57.Peak
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace Frame
variable (D : Frame G) {i j k : V}

theorem other (hi : ¬ whole (D.z i)) : ∃ j ∈ D.orbit i, j ≠ i := by
  apply exists_mem_ne
  by_contra! hc
  have he : D.orbit i = {i} := by
    ext j
    rw [mem_singleton]
    exact ⟨fun hj => card_le_one.mp hc j hj i (D.refl i),fun h => h ▸ D.refl i⟩
  have hr := D.rational_sum i 1
  rw [he,sum_singleton,pow_one] at hr
  exact hi (integer_of_rat (D.integral i) hr)

def mate (i : V) := if h : ¬ whole (D.z i) then (D.other h).choose else i

theorem within (i : V) : D.mate i ∈ D.orbit i := by
  unfold mate
  split
  · rename_i hi; exact (D.other hi).choose_spec.1
  · exact D.refl i

theorem mate_ne (hi : ¬whole (D.z i)) : D.mate i ≠ i := by
  rw [mate,dif_pos hi]
  exact (D.other hi).choose_spec.2

theorem free_of_ne (hj : j ∈ D.orbit i) (hn : j ≠ i) : ¬whole (D.z i) := by
  rintro ⟨a,ha⟩
  exact hn (D.transfer hj ha)

theorem free_mate (hi : ¬whole (D.z i)) : ¬whole (D.z (D.mate i)) :=
  D.free_of_ne (by rw [D.same_orbit (D.within i)]; exact D.refl i) (D.mate_ne hi).symm

theorem pair (hi : ¬whole (D.z i)) : D.orbit i = {i,D.mate i} := by
  apply Eq.symm
  apply eq_of_subset_of_card_le
  · exact insert_subset (D.refl i) (singleton_subset_iff.mpr (D.within i))
  · rw [card_pair (D.mate_ne hi).symm]
    exact D.short i

theorem twice (i : V) : D.mate (D.mate i) = i := by
  by_cases hi : ¬whole (D.z i)
  · have he := D.within (D.mate i)
    rw [D.same_orbit (D.within i),D.pair hi,mem_insert,mem_singleton] at he
    exact he.resolve_right (D.mate_ne (D.free_mate hi))
  · have he : D.mate i = i := by rw [mate,dif_neg hi]
    rw [he,he]

theorem sum_power (hi : ¬whole (D.z i)) (k : ℕ) :
    rat (D.z i ^ k + D.z (D.mate i) ^ k) := by
  have hr := D.rational_sum i k
  rw [D.pair hi,sum_pair (D.mate_ne hi).symm] at hr
  exact hr

theorem trace_pair (hi : ¬whole (D.z i)) : rat (D.z i + D.z (D.mate i)) :=
  by simpa using D.sum_power hi 1

theorem match_block (i : V) : D.code.block i = D.code.block (D.mate i) :=
  D.mem.mp (D.within i)

end Frame

end A57.Triple
end
