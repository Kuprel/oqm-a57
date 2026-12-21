import A57.Sizes.Pointwise

/-!
# Finite differences isolate the connected graphs of given ranks
-/
set_option autoImplicit false
noncomputable section
namespace A57.Sizes
open Finset Matrix
open scoped Classical

open SpectralMixing SimpleGraph
variable {n : ℕ} (o : Fin n) (a b c : ℕ)

def connectedBelow := below o a b (n+1) - below o a b n

def rowBelow := connectedBelow o (a+1) b - connectedBelow o a b

def cell := rowBelow o a (b+1) - rowBelow o a b

theorem count_below :
    below o a b c = ∑ G : SimpleGraph (Fin n), if Score o a b c G then 1 else 0 := by
  rw [below_eq,← sum_boole,← (labelled n).sum_comp]
  exact sum_congr rfl fun G _ => by simp only [pass]

theorem step (x y : ℕ) (P : Prop) [Decidable P] :
    (if P ∧ x < y+1 then (1:ℤ) else 0) - (if P ∧ x < y then 1 else 0) =
    if P ∧ x = y then 1 else 0 := by
  by_cases h : P
  · simp only [h,true_and]
    split_ifs <;> omega
  · simp [h]

theorem count_connectedBelow :
    connectedBelow o a b =
      ∑ G : SimpleGraph (Fin n), if G.Connected ∧ (cross (G.adjMatrix ℝ)).rank < a ∧
        (wide (G.adjMatrix ℝ)).rank < b then 1 else 0 := by
  rw [connectedBelow,count_below,count_below,← sum_sub_distrib]
  apply sum_congr rfl
  intro G _
  have h := (anchored o (G.adjMatrix ℝ)).rank_le_card_width
  rw [Fintype.card_fin] at h
  have he := anchored_rank G o
  rw [Fintype.card_fin] at he
  simp only [Score,← and_assoc,step,he]
  split_ifs <;> first | rfl | tauto

theorem count_rowBelow :
    rowBelow o a b =
      ∑ G : SimpleGraph (Fin n), if G.Connected ∧ (cross (G.adjMatrix ℝ)).rank = a ∧
        (wide (G.adjMatrix ℝ)).rank < b then 1 else 0 := by
  rw [rowBelow,count_connectedBelow,count_connectedBelow,← sum_sub_distrib]
  apply sum_congr rfl
  intro G _
  simp only [and_comm (a := _ < a+1),and_comm (a := _ < a),and_comm (a := _ = a),
    ← and_assoc,step]

theorem count_cell :
    cell o a b =
      ∑ G : SimpleGraph (Fin n), if G.Connected ∧ (cross (G.adjMatrix ℝ)).rank = a ∧
        a + (timeAverage G).rank = b then 1 else 0 := by
  rw [cell,count_rowBelow,count_rowBelow,← sum_sub_distrib]
  apply sum_congr rfl
  intro G _
  simp only [← and_assoc,step,physical_gain]
  by_cases e : (cross (G.adjMatrix ℝ)).rank = a <;> simp [e]

end A57.Sizes
end
