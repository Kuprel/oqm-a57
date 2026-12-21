import A57.Triple.Bill
import A57.Triple.Margins

/-!
# The remaining budget after removing the integer columns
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

open Signs
variable {f : V}

theorem total_budget (hp : Positive D.modes f) :
    (∑ i ∈ D.singles f, cost (D.z i)) + (∑ i ∈ D.pairs f, D.bill i)
      ≤ (Fintype.card V:ℝ)*(Fintype.card V-1:ℝ) := by
  have hs : D.kept f ⊆ univ.erase f := by
    intro i hi
    exact mem_erase.mpr ⟨fun e => D.kept_iff.mp hi (congrArg _ e),mem_univ _⟩
  unfold bill
  rw [← D.decomposition f (fun i => cost (D.z i))]
  exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans
    (Signs.budget D.modes hp)

theorem single_bill (f : V) :
    ∃ l : ℕ, (D.singles f).card ≤ l + 1 ∧
      threshold l ≤ 3 * ∑ i ∈ D.singles f, cost (D.z i) := by
  obtain ⟨x,hx⟩ := unique_cost D.modes D.rank.le D.odd D.simple
  let s := D.singles f
  refine ⟨(s.erase x).card,?_,?_⟩
  · change s.card ≤ _
    by_cases e : x ∈ s
    · exact (card_erase_add_one e).symm.le
    rw [erase_eq_of_notMem e]
    omega
  have hw (i) (hi : i ∈ s.erase x) : whole (D.z i) :=
    (mem_filter.mp (mem_erase.mp hi).2).2
  refine (one_list _ D.z hw ?_).trans ?_
  · intro i hi j hj he
    exact hx i j (mem_erase.mp hi).1 (mem_erase.mp hj).1 (hw i hi) (hw j hj) he
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => sq_nonneg _))
    (by norm_num)

theorem balance (hp : Positive D.modes f) :
    ∃ l : ℕ, Fintype.card V ≤ 2*(D.pairs f).card + l + (D.orbit f).card + 1 ∧
      threshold l + 3*(∑ i ∈ D.pairs f, D.bill i)
        ≤ 3*((Fintype.card V:ℝ)*(Fintype.card V-1:ℝ)) := by
  obtain ⟨l,hl,hh⟩ := D.single_bill f
  refine ⟨l,by have := D.size_eq f; omega,?_⟩
  linarith [D.total_budget hp]

end Frame

end A57.Triple
end
