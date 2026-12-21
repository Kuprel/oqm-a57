import A57.Sizes.Differences

/-!
# A formula for every order and every target rank
-/
set_option autoImplicit false
noncomputable section
namespace A57.Sizes
open Finset Matrix
open scoped Classical

open SpectralMixing SimpleGraph
variable {n : ℕ}

def numberAt (o : Fin n) (r : ℕ) :=
  ∑ a ∈ range (n*n+1), cell o a (a+r)

/-- The argument n alone specifies the integer array and the six
determinants. The target rank selects a diagonal in the count table. -/
def number (n r : ℕ) : ℤ :=
  if h : n = 0 then 0 else numberAt ⟨0, Nat.pos_of_ne_zero h⟩ r

theorem numberAt_eq (o : Fin n) (r : ℕ) :
    numberAt o r =
      ∑ G : SimpleGraph (Fin n), if G.Connected ∧ (timeAverage G).rank = r then 1 else 0 := by
  unfold numberAt
  simp only [count_cell,add_right_inj]
  rw [sum_comm]
  apply sum_congr rfl
  intro G _
  have hh := (cross (G.adjMatrix ℝ)).rank_le_card_height
  rw [Fintype.card_prod,Fintype.card_fin] at hh
  have hm : (cross (G.adjMatrix ℝ)).rank ∈ range (n*n+1) := mem_range.mpr (by omega)
  rw [sum_eq_single_of_mem _ hm]
  · simp
  intro i _ hi
  simp [Ne.symm hi]

theorem number_eq (n r : ℕ) :
    number n r =
      ((univ.filter fun G : SimpleGraph (Fin n) => G.Connected ∧
        (timeAverage G).rank = r).card : ℤ) := by
  rw [number,← sum_boole]
  split
  · subst n
    symm
    refine sum_eq_zero fun G _ => ?_
    have hn : ¬ G.Connected := fun h => by
      obtain ⟨i⟩ := h.nonempty
      exact Fin.elim0 i
    simp [hn]
  exact numberAt_eq _ r

theorem positive (n r : ℕ) :
    0 < number n r ↔ ∃ G : SimpleGraph (Fin n), G.Connected ∧ (timeAverage G).rank = r := by
  rw [number_eq]
  simp only [Int.natCast_pos,Finset.card_pos,Finset.Nonempty,mem_filter,mem_univ,true_and]

end A57.Sizes
end
