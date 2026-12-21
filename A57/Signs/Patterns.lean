import A57.Signs.Selection

/-!
# Each of the four sign patterns has the same multiplicity

Expanding the two indicator factors uses only the three vanishing
sums in Patterns. A permutation preserving the signs acts within each
cell, so moving a point forces its level to have size at least eight.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Signs.Sides
open Matrix Finset SpectralMixing A57.Order
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : Modes (G.adjMatrix ℝ)}
  {S : Sides D} {i j : V}

def cell (S : Sides D) (i j u : V) :=
  (S.level (S.side u)).filter fun v => S.sign i v = S.sign i u ∧ S.sign j v = S.sign j u

theorem indicator (S : Sides D) (i j u v : V) (b : Bool) :
    (if S.side v = b then (1 : ℝ) else 0) + S.sign i u * S.part i b v +
      S.sign j u * S.part j b v +
      (S.sign i u * (S.sign j u : ℝ)) * (S.part i b v * S.part j b v) =
    4 * (if S.side v = b ∧ S.sign i v = S.sign i u ∧ S.sign j v = S.sign j u
      then (1 : ℝ) else 0) := by
  by_cases h : S.side v = b
  · rcases S.one i u with a|a <;> rcases S.one i v with c|c <;>
      rcases S.one j u with d|d <;> rcases S.one j v with e|e <;>
      norm_num [a,c,d,e,part,h]
  · simp [h,part]

namespace Patterns
variable (P : S.Patterns i j)
include P

theorem count (u : V) : (S.level (S.side u)).card = 4 * (S.cell i j u).card := by
  have h := sum_congr (s₁ := univ) rfl fun v _ => S.indicator i j u v (S.side u)
  have hb := P.both (S.side u)
  unfold dotProduct at hb
  simp only [sum_add_distrib,← Finset.mul_sum,P.left,P.right,hb,
    mul_zero,add_zero,sum_boole] at h
  unfold cell level
  rw [filter_filter]
  exact_mod_cast h

theorem divisible (b : Bool) : 4 ∣ (S.level b).card := by
  refine ⟨(S.cell i j (S.rep b)).card,?_⟩
  simpa only [S.chosen] using P.count (S.rep b)

theorem moved {u v : V} (hne : u ≠ v) (hb : S.side v = S.side u)
    (hi : S.sign i v = S.sign i u) (hj : S.sign j v = S.sign j u) :
    8 ≤ (S.level (S.side u)).card := by
  have sub : ({u,v} : Finset V) ⊆ S.cell i j u := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl <;> simp [cell,S.mem,hb,hi,hj]
  have h := card_le_card sub
  rw [card_pair hne] at h
  rw [P.count]
  omega

end Patterns
end A57.Signs.Sides
end
