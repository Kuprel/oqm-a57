import A57.Sixteen.Frame

/-!
# Without integer eigenvalues the two classes are equally large

Every column lies below or above its quadratic partner. Either half
gives mutually orthogonal sign parts on both classes. Counting shows
that both classes and both halves have the same size.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Signs.Sides
open Matrix Finset SpectralMixing A57.Order
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : Modes (G.adjMatrix ℝ)} (S : Sides D)

/-- The columns whose eigenvalue is the smaller root of its plane. -/
def below : Finset V := univ.filter fun i => D.energy i < S.partner i

/-- The columns whose eigenvalue is the larger root of its plane. -/
def above : Finset V := univ.filter fun i => S.partner i < D.energy i

variable (hw : ∀ i, ¬ whole (D.energy i))
include hw

theorem apart (i : V) : D.energy i ≠ S.partner i := by
  intro h
  unfold partner at h
  exact S.not_rational (hw i) (((S.block i false false : ℚ) + S.block i true true) / 2)
    (by push_cast; linarith)

theorem below_orthogonal (b : Bool) : S.Orthogonal S.below b := by
  intro i hi j hj hne
  have hi' : D.energy i < S.partner i := (mem_filter.mp hi).2
  have hj' : D.energy j < S.partner j := (mem_filter.mp hj).2
  have he : D.energy j ≠ D.energy i := fun h => hne (unique S.split S.rank (hw j) i h).symm
  by_cases h : D.energy j = S.partner i
  · rw [dotProduct_comm]
    refine S.orthogonal (hw j) he.symm (fun g => ?_) b (S.sees (hw i) b)
    linarith
  · exact S.orthogonal (hw i) he h b (S.sees (hw j) b)

theorem above_orthogonal (b : Bool) : S.Orthogonal S.above b := by
  intro i hi j hj hne
  have hi' : S.partner i < D.energy i := (mem_filter.mp hi).2
  have hj' : S.partner j < D.energy j := (mem_filter.mp hj).2
  have he : D.energy j ≠ D.energy i := fun h => hne (unique S.split S.rank (hw j) i h).symm
  by_cases h : D.energy j = S.partner i
  · rw [dotProduct_comm]
    refine S.orthogonal (hw j) he.symm (fun g => ?_) b (S.sees (hw i) b)
    linarith
  · exact S.orthogonal (hw i) he h b (S.sees (hw j) b)

theorem halves :
    S.below.card = (S.level false).card ∧ (S.level true).card = (S.level false).card ∧
      Fintype.card V = 2 * (S.level false).card := by
  have h1 : S.below.card + S.above.card = Fintype.card V := by
    have hu : S.below ∪ S.above = univ := by
      ext i
      simp only [below,above,mem_union,mem_filter,mem_univ,true_and,iff_true]
      exact lt_or_gt_of_ne (S.apart hw i)
    have hd : Disjoint S.below S.above := by
      rw [disjoint_left]
      intro i hi hj
      exact lt_asymm (mem_filter.mp hi).2 (mem_filter.mp hj).2
    rw [← card_univ,← hu,card_union_of_disjoint hd]
  have h2 : (S.level true).card + (S.level false).card = Fintype.card V := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun u => S.side u = true)
    simpa [level] using h
  have a := S.family_le (S.below_orthogonal hw false)
  have b := S.family_le (S.below_orthogonal hw true)
  have c := S.family_le (S.above_orthogonal hw false)
  have d := S.family_le (S.above_orthogonal hw true)
  omega

theorem below_card (b : Bool) : S.below.card = (S.level b).card := by
  obtain ⟨h1,h2,_⟩ := S.halves hw
  cases b
  · exact h1
  · rw [h1,h2]

end A57.Signs.Sides
end
