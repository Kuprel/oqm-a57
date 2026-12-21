import A57.Hankel.Prefixes
import A57.Hankel.Evaluation

/-!
# An order n problem needs at most n+1 tests for a pivot

Try the first k columns at the first mark and the first n-k at the
second. One of these choices works whenever the word has a realization.
-/
set_option autoImplicit false
namespace A57.Hankel
open Matrix Finset A57.Boundary
variable {V : Type*} [Fintype V] [LinearOrder V]

omit [LinearOrder V] in
def layout (e : V ≃ Fin (Fintype.card V)) (k : ℕ) : Pivots V :=
  fun i => if (e i).val < k then (false,e i)
    else (true,⟨(e i).val - k,lt_of_le_of_lt (Nat.sub_le _ _) (e i).isLt⟩)

theorem spans_iff (X : Mat V) :
    Submodule.span ℚ (Set.range X.col) = ⊤ ↔ X.det ≠ 0 := by
  rw [← Matrix.range_mulVecLin,LinearMap.range_eq_top,← isUnit_iff_ne_zero,
    ← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_surjective_iff_isUnit]
  rfl

theorem short_basis (e : V ≃ Fin (Fintype.card V))
    {M : Mat V} {q : Bool → V} {p : Pivots V} (h : (columns M q p).det ≠ 0) :
    ∃ k ≤ Fintype.card V, (columns M q (layout e k)).det ≠ 0 := by
  let u := fun (b : Bool) (j : ℕ) => M ^ j *ᵥ seed q (some b)
  have step (b : Bool) (j : ℕ) : M.mulVecLin (u b j) = u b (j+1) := by
    rw [Matrix.mulVecLin_apply]
    simp only [u,mulVec_mulVec,pow_succ']
  have hp := Prefix.pair (step false) (step true)
  rw [Module.finrank_pi] at hp
  obtain ⟨k,hk,cover⟩ := hp
  refine ⟨k,hk,(spans_iff _).mp ?_⟩
  let W := Submodule.span ℚ (Set.range (columns M q (layout e k)).col)
  have first (j : ℕ) (hj : j < k) : u false j ∈ W := by
    apply Submodule.subset_span
    refine ⟨e.symm ⟨j,lt_of_lt_of_le hj hk⟩,?_⟩
    simp [col_walk,layout,hj,u]
  have second (j : ℕ) (hj : j < Fintype.card V - k) : u true j ∈ W := by
    apply Submodule.subset_span
    refine ⟨e.symm ⟨k+j,by omega⟩,?_⟩
    simp [col_walk,layout,u]
  obtain ⟨ha,hb⟩ := cover W first second
  have hsub : Submodule.span ℚ (Set.range (columns M q p).col) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [col_walk]
    change u (p i).1 (p i).2.val ∈ W
    cases (p i).1
    · exact ha _
    · exact hb _
  rw [(spans_iff _).mpr h] at hsub
  exact top_unique hsub

theorem short_pivot (e : V ≃ Fin (Fintype.card V)) {w : Word V} (ht : 0 < top w) :
    ∃ k ≤ Fintype.card V, (form w (layout e k) false).det ≠ 0 := by
  rw [top_eq] at ht
  obtain ⟨p,hd⟩ := exists_pivot w ht
  have hc : 0 < count w p := (count_eq hd).symm ▸ ht
  rw [count,cached_eq] at hc
  obtain ⟨U,hU⟩ := card_pos.mp hc
  have he : Fintype.card V = Fintype.card ↥((space w p).shell p U) := by
    rw [Fintype.card_coe]
    exact (Space.accepted.mp hU).2.2.2.2.symm
  let a : Choices (space w p) w p := ⟨⟨U,hU⟩,Fintype.equivOfCardEq he⟩
  have hw := a.model.record a.valid
  obtain ⟨k,hk,hl⟩ := short_basis e ((nonsingular p a.symmetric hw).mp hd)
  exact ⟨k,hk,(nonsingular _ a.symmetric hw).mpr hl⟩

end A57.Hankel
