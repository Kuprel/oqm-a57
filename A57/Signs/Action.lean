import A57.Signs.Characters

/-!
# A single noninteger column distinguishes the two levels

If its two amplitudes agreed up to sign, the eigenvalue would be an
integer. An automorphism therefore preserves the levels. At any repeated
root it must preserve the two supported lines separately as well.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Signs
open Matrix Finset SpectralMixing A57.Order
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : Modes (G.adjMatrix ℝ)}

theorem ext_row (D : Modes (G.adjMatrix ℝ)) {u v : V}
    (h : ∀ i, D.Q u i = D.Q v i) : u = v := by
  have he : (D.Q * D.Qᵀ) u v = (D.Q * D.Qᵀ) v v := by
    simp only [Matrix.mul_apply,h]
  by_contra hn
  simp [D.rows,hn] at he

namespace Sides
variable (S : Sides D) {i : V}

theorem separates (hi : ¬ whole (D.energy i)) : S.amp i false ^ 2 ≠ S.amp i true ^ 2 := by
  intro e
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h|h
  · have := S.independent hi (x := 1) (y := -1) (by simp [h])
    norm_num at this
  · have := S.independent hi (x := 1) (y := 1) (by simp [h])
    norm_num at this

theorem preserves (hi : ¬ whole (D.energy i)) (e : symmetries G) (u : V) :
    S.side (e.val u) = S.side u := by
  obtain ⟨s,hs,he⟩ := character_simple S.split S.rank hi e
  have eq : (S.amp i (S.side (e.val u)))^2 = (S.amp i (S.side u))^2 := by
    have h := congrArg (· ^ 2) (he u)
    rw [mul_pow,hs,one_mul,S.entry (e.val u),S.entry u,mul_pow,mul_pow,S.sq,S.sq,
      one_mul,one_mul] at h
    exact h
  cases h : S.side (e.val u) <;> cases g : S.side u <;> try rfl
  · exact (S.separates hi (by rwa [h,g] at eq)).elim
  · exact (S.separates hi (by rw [h,g] at eq; exact eq.symm)).elim

structure Action (S : Sides D) (e : symmetries G) where
  s : V → ℝ
  acts : ∀ i, Acts D e i (s i)
  preserves : ∀ u, S.side (e.val u) = S.side u

def action (hi : ¬ whole (D.energy i)) (e : symmetries G) : S.Action e := by
  have hex (j : V) : ∃ s, Acts D e j s := by
    refine character e (fun k hne he u => ?_)
    rcases mul_eq_zero.mp (S.split j k hne he u) with h|h
    · rw [(S.eq_zero _ _).mpr (by rw [S.preserves hi e u]; exact (S.eq_zero _ _).mp h),
        zero_mul]
    · rw [h,mul_zero]
  exact ⟨fun j => (hex j).choose,fun j => (hex j).choose_spec,S.preserves hi e⟩

namespace Action
variable {S} {e f : symmetries G} (E : S.Action e)

theorem at_vertex (i u : V) : D.Q (e.val u) i = E.s i * D.Q u i := (E.acts i).2 u

theorem signs (i : V) : E.s i = 1 ∨ E.s i = -1 :=
  sq_eq_sq_iff_eq_or_eq_neg.mp ((E.acts i).1.trans (one_pow 2).symm)

include E in
theorem involution : e^2 = 1 := by
  rw [_root_.sq]
  refine Subtype.ext (Equiv.ext fun u => ext_row D fun i => ?_)
  change D.Q (e.val (e.val u)) i = D.Q u i
  rw [E.at_vertex,E.at_vertex,← mul_assoc,← _root_.sq,(E.acts _).1,one_mul]

include E in
theorem commute (F : S.Action f) : e*f = f*e := by
  refine Subtype.ext (Equiv.ext fun u => ext_row D fun i => ?_)
  change D.Q (e.val (f.val u)) i = D.Q (f.val (e.val u)) i
  rw [E.at_vertex,F.at_vertex,F.at_vertex,E.at_vertex,mul_left_comm]

end Action
end Sides
end A57.Signs
end
