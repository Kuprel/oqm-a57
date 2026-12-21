import A57.Sizes.Ties
import A57.Sizes.Orders
import A57.Gap

/-!
# One entry suffices for the simple spectrum count
-/
set_option autoImplicit false
noncomputable section
namespace A57.Sizes
open Finset Matrix
open scoped Classical

open SpectralMixing SimpleGraph
variable {n : ℕ}

def simple (n r : ℕ) : ℤ :=
  let a := n*(n-1)
  if h : n = 0 then 0 else cell ⟨0,Nat.pos_of_ne_zero h⟩ a (a+r)

theorem simple_eq (n r : ℕ) :
    simple n r =
      ((univ.filter fun G : SimpleGraph (Fin n) => G.Connected ∧
        (G.adjMatrix ℝ).charpoly.roots.Nodup ∧ (timeAverage G).rank = r).card : ℤ) := by
  rw [simple,← sum_boole]
  split
  · subst n
    symm
    refine sum_eq_zero fun G _ => ?_
    have hn : ¬ G.Connected := fun h => by obtain ⟨i⟩ := h.nonempty; exact Fin.elim0 i
    simp [hn]
  rw [count_cell]
  refine sum_congr rfl fun G _ => ?_
  have he := cross_max (adjacency_hermitian G)
  rw [Fintype.card_fin] at he
  simp only [he,add_right_inj]

theorem repeated_eq (n r : ℕ) :
    number n r - simple n r =
      ((univ.filter fun G : SimpleGraph (Fin n) => G.Connected ∧
        ¬(G.adjMatrix ℝ).charpoly.roots.Nodup ∧ (timeAverage G).rank = r).card : ℤ) := by
  rw [number_eq,simple_eq,← sum_boole,← sum_boole,← sum_boole,← sum_sub_distrib]
  refine sum_congr rfl fun G _ => ?_
  by_cases h : (G.adjMatrix ℝ).charpoly.roots.Nodup <;> simp [h]

theorem shortcut (hn : ¬4 ∣ n ∨ n < 128 ∧ n ≠ 4) :
    number n 2 = simple n 2 := by
  rw [← sub_eq_zero,repeated_eq]
  suffices he : (univ.filter fun G : SimpleGraph (Fin n) => G.Connected ∧
      ¬(G.adjMatrix ℝ).charpoly.roots.Nodup ∧ (timeAverage G).rank = 2) = ∅ by
    rw [he,card_empty,Nat.cast_zero]
  apply eq_empty_of_forall_notMem
  intro G hg
  obtain ⟨hc,ht,hr⟩ := (mem_filter.mp hg).2
  rcases repeated_gap hc hr ht with hi|h
  · obtain ⟨e⟩ := hi
    have he := e.card_eq
    simp only [Fintype.card_fin] at he
    omega
  · have hd := (repeated_order hc hr (by omega) ht).1
    simp only [Fintype.card_fin] at hd h
    omega

end A57.Sizes
end
