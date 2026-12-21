import A57.Signs.Action

/-!
# A fixed point with a nontrivial action would force eight moved points

Fixing one vertex fixes its whole level. Every noninteger mode sees
that vertex, so both balanced sign patterns are preserved pointwise.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Signs
open Matrix Finset SpectralMixing A57.Order
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : Modes (G.adjMatrix ℝ)}
  {S : Sides D} {e : symmetries G} {u v : V}

def moved (e : symmetries G) := univ.filter fun u => e.val u ≠ u

omit [DecidableRel G.Adj] in
theorem moves_iff (v : V) : v ∈ moved e ↔ e.val v ≠ v := by simp [moved]

omit [DecidableRel G.Adj] in
theorem moves (h : e ≠ 1) : ∃ v, e.val v ≠ v := by
  by_contra! h'
  exact h (Subtype.ext (Equiv.ext h'))

namespace Sides.Action
variable (E : S.Action e)

theorem sees_fixed (hu : e.val u = u) (i : V) (h : D.Q u i ≠ 0) : E.s i = 1 := by
  apply mul_right_cancel₀ h
  rw [← E.at_vertex,hu,one_mul]

include E in
theorem fixes (hu : e.val u = u) (hv : S.side v = S.side u) : e.val v = v := by
  refine ext_row D fun i => ?_
  rw [E.at_vertex]
  by_cases h : D.Q u i = 0
  · have hz : D.Q v i = 0 := (S.eq_zero _ _).mpr (hv.symm ▸ (S.eq_zero _ _).mp h)
    rw [hz,mul_zero]
  · rw [E.sees_fixed hu i h,one_mul]

include E in
theorem same_sign (hu : e.val u = u) {i : V} (hi : ¬ whole (D.energy i)) (v : V) :
    S.sign i (e.val v) = S.sign i v := by
  have h : D.Q u i ≠ 0 := mt (S.eq_zero _ _).mp (S.sees hi _)
  unfold sign
  rw [E.preserves,E.at_vertex,E.sees_fixed hu i h,one_mul]

include E in
theorem lower {i j : V} (P : S.Patterns i j) (hu : e.val u = u) (h : e ≠ 1) :
    8 ≤ (moved e).card := by
  obtain ⟨v,hv⟩ := moves h
  have h₁ := P.moved (Ne.symm hv) (E.preserves v)
    (E.same_sign hu P.first v) (E.same_sign hu P.second v)
  apply h₁.trans
  apply card_le_card
  intro x hx
  exact (moves_iff _).mpr (fun hx' => hv (E.fixes hx' ((S.mem _ _).mp hx).symm))

end Sides.Action
end A57.Signs
end
