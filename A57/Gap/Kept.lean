import A57.Gap.Reserve

/-!
# Deleting the positive mode, or its entire plane

A charge P is made for every dimension retained. Deleting a single
dimension rather than two earns another P in the comparison.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Signs
open Matrix Finset SpectralMixing A57.Order
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : Modes (G.adjMatrix ℝ)}

namespace Sides
variable (S : Sides D) {i j f : V}

def kept (f : V) := (univ.erase f).erase (S.mate f)

theorem kept_iff : i ∈ S.kept f ↔ i ≠ f ∧ i ≠ S.mate f := by
  simp [kept,and_comm]

theorem paired (he : i ∈ S.kept f) : S.mate i ∈ S.kept f := by
  obtain ⟨h,h'⟩ := S.kept_iff.mp he
  refine S.kept_iff.mpr ⟨fun e => h' ?_,fun e => h (S.involution.injective e)⟩
  rw [← e,S.involution i]

theorem complement (he : i ∈ S.kept f) (hi : ¬ whole (D.energy i)) :
    D.energy i ≠ S.partner f := by
  intro e
  by_cases h : ¬ whole (D.energy f)
  · exact (S.kept_iff.mp he).2 (unique S.split S.rank hi _ (e.trans (S.mate_eq h).symm))
  · obtain ⟨z,hz⟩ := not_not.mp h
    apply hi
    refine ⟨S.block f false false+S.block f true true-z,?_⟩
    rw [e,partner,hz]
    push_cast
    rfl

theorem exact_cost (hi : ¬ whole (D.energy i)) (hp : Positive D i) :
    (∑ j ∈ S.kept i, cost (D.energy j)) =
      (Fintype.card V : ℝ) * (Fintype.card V-1:ℝ) - S.leakage i := by
  rw [kept,sum_erase_eq_sub (mem_erase.mpr ⟨S.mate_ne hi,mem_univ _⟩),
    sum_erase_eq_sub (mem_univ _),sum_squares,S.all_edges hi hp,sub_sub,leakage]
  rw [S.pair_cost hi,← S.sizes]
  push_cast
  unfold cost
  ring

theorem charge (hr : Repeats D) (hp : Positive D f) {b P : ℝ} (hb : 0 ≤ b)
    (hP : b * S.reserve ≤ P) :
    ((Fintype.card V:ℝ)-2)*P + b*S.reserve - b*((Fintype.card V:ℝ)*(Fintype.card V-1:ℝ)) ≤
      (S.kept f).card*P - b * ∑ j ∈ S.kept f, cost (D.energy j) := by
  have hd : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨f⟩
  by_cases h : ¬ whole (D.energy f)
  · have hm := S.mate_ne h
    have hcard : ((S.kept f).card:ℝ)+2 = Fintype.card V := by
      exact_mod_cast (show (S.kept f).card+2 = Fintype.card V by
        have he := card_erase_add_one (mem_erase.mpr ⟨hm,mem_univ (S.mate f)⟩)
        have ht := card_erase_add_one (mem_univ f)
        rw [card_univ] at ht
        unfold kept
        omega)
    rw [S.exact_cost h hp,← hcard]
    linarith [mul_le_mul_of_nonneg_left (S.saved h hp hr) hb]
  · have he : S.kept f = univ.erase f := by simp [kept,mate,h]
    have hcard : ((univ.erase f).card:ℝ)+1 = Fintype.card V := by
      exact_mod_cast (show (univ.erase f).card + 1 = Fintype.card V by
        rw [card_erase_add_one (mem_univ f),card_univ])
    rw [he]
    linarith [mul_le_mul_of_nonneg_left (budget D hp) hb,congrArg (· * P) hcard]

end Sides
end A57.Signs
end
