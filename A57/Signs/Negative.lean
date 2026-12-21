import A57.Signs.Movement

/-!
# The negative modes are supported integer columns of one parity

In the presence of a fixed point all negative columns vanish on
its class. Their integer eigenvalues have distinct absolute odd
shifts. This obtains a cubic lower bound for their squared norm.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Signs.Sides.Action
open Matrix Finset SpectralMixing A57.Order
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : Modes (G.adjMatrix ℝ)}
  {S : Sides D} {e : symmetries G} {u i j : V} (E : S.Action e)

def neg := univ.filter fun i => E.s i = -1

theorem minus (i : V) : i ∈ E.neg ↔ E.s i = -1 := by simp [neg]

theorem vanishes (hu : e.val u = u) (hi : i ∈ E.neg) : S.amp i (S.side u) = 0 := by
  apply (S.eq_zero _ _).mp
  by_contra h
  have h₁ := E.sees_fixed hu i h
  rw [(E.minus i).mp hi] at h₁
  norm_num at h₁

theorem signed (hu : e.val u = u) (hi : i ∈ E.neg) :
    D.energy i = S.block i (!S.side u) (!S.side u) :=
  (S.internal i (!S.side u) (by simpa using E.vanishes hu hi)).1

theorem distinct (hu : e.val u = u) (hi : i ∈ E.neg) (hj : j ∈ E.neg)
    (h : cost (D.energy i) = cost (D.energy j)) : i = j := by
  have hn (l : V) (hl : l ∈ E.neg) : S.amp l (!S.side u) ≠ 0 := by
    have h0 := E.vanishes hu hl
    have h1 := S.nonzero l
    cases hb : S.side u <;> rw [hb] at h0
    · exact h1.resolve_left (not_not.mpr h0)
    · exact h1.resolve_right (not_not.mpr h0)
  have hh : D.energy i = D.energy j := by
    rw [E.signed hu hi,E.signed hu hj] at h ⊢
    rw [same_value h (S.parity i j _ _)]
  by_contra hne
  exact mul_ne_zero (hn i hi) (hn j hj) (S.split i j hne hh (S.rep (!S.side u)))

theorem cubic (hu : e.val u = u) :
    threshold E.neg.card ≤ 3 * ∑ i ∈ E.neg, cost (D.energy i) :=
  one_list _ _ (fun _ hi => ⟨_,E.signed hu hi⟩)
    (fun _ hi _ hj h => E.distinct hu hi hj h)

end A57.Signs.Sides.Action
end
