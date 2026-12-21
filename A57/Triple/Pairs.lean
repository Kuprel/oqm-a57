import A57.Triple.Overlap

/-!
# Keep every pair except the block containing the positive column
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

variable {f : V}

def kept (f : V) := univ.filter fun i => D.code.block i ≠ D.code.block f

def singles (f : V) := (D.kept f).filter fun i => whole (D.z i)

def pairs (f : V) := (D.kept f).filter fun i => D.z (D.mate i) < D.z i

theorem kept_iff : i ∈ D.kept f ↔ D.code.block i ≠ D.code.block f := by simp [kept]

theorem pair_iff : i ∈ D.pairs f ↔
    D.code.block i ≠ D.code.block f ∧ D.z (D.mate i) < D.z i := by
  rw [pairs,mem_filter,D.kept_iff]

theorem remains (hi : i ∈ D.kept f) : D.mate i ∈ D.kept f :=
  D.kept_iff.mpr ((D.match_block i) ▸ D.kept_iff.mp hi)

theorem free (hi : i ∈ D.pairs f) : ¬whole (D.z i) :=
  D.free_of_ne (D.within i) (fun e => (D.pair_iff.mp hi).2.ne (congrArg _ e))

theorem different (hi : i ∈ D.pairs f) (hj : j ∈ D.pairs f) (hn : i ≠ j) :
    D.code.block i ≠ D.code.block j := by
  intro he
  have hh := D.mem.mpr he
  rw [D.pair (D.free hi),mem_insert,mem_singleton] at hh
  have hh' := hh.resolve_left hn.symm
  have h1 := (D.pair_iff.mp hi).2
  have h2 := (D.pair_iff.mp hj).2
  rw [hh',D.twice] at h2
  exact h1.not_ge h2.le

theorem decomposition (f : V) (g : V → ℝ) :
    (∑ i ∈ D.kept f, g i) =
    (∑ i ∈ D.singles f, g i) + ∑ i ∈ D.pairs f, (g i + g (D.mate i)) := by
  rw [← sum_filter_add_sum_filter_not (D.kept f) (fun i => whole (D.z i)),sum_add_distrib]
  congr 1
  rw [← sum_filter_add_sum_filter_not _ (fun i => D.z (D.mate i) < D.z i)]
  have he : ((D.kept f).filter fun i => ¬whole (D.z i)).filter
      (fun i => D.z (D.mate i) < D.z i) = D.pairs f := by
    ext u
    rw [mem_filter,mem_filter]
    exact ⟨fun h => mem_filter.mpr ⟨h.1.1,h.2⟩,fun h =>
      ⟨⟨(mem_filter.mp h).1,D.free h⟩,(mem_filter.mp h).2⟩⟩
  rw [he]
  congr 1
  symm
  apply sum_bij' (fun i _ => D.mate i) (fun i _ => D.mate i)
  · intro i hi
    obtain ⟨hk,hq⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨D.remains hk,D.free_mate (D.free hi)⟩,?_⟩
    rw [D.twice]
    exact not_lt.mpr hq.le
  · intro i hi
    simp only [mem_filter] at hi
    obtain ⟨⟨hk,hn⟩,hq⟩ := hi
    refine mem_filter.mpr ⟨D.remains hk,?_⟩
    rw [D.twice]
    exact lt_of_le_of_ne (le_of_not_gt hq) (D.simple.ne (D.mate_ne hn).symm)
  · exact fun i _ => D.twice i
  · exact fun i _ => D.twice i
  · exact fun _ _ => rfl

theorem size_eq (f : V) :
    Fintype.card V = (D.orbit f).card + (D.singles f).card + 2 * (D.pairs f).card := by
  have he := D.decomposition f (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one,one_add_one_eq_two] at he
  have ht : (D.kept f).card = (D.singles f).card + (D.pairs f).card * 2 :=
    by exact_mod_cast he
  have hq := card_filter_add_card_filter_not (s := univ) (fun i => D.code.block i = D.code.block f)
  have hh : univ.filter (fun i => D.code.block i = D.code.block f) = D.orbit f := by
    ext i
    rw [mem_filter,D.mem,eq_comm]
    simp
  rw [hh,card_univ] at hq
  change _ + (D.kept f).card = _ at hq
  omega

end Frame

end A57.Triple
end
