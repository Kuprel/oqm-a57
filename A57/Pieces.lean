import A57.Balance

/-!
# The geometry of the retained pieces

The key equality expresses the distance to a parity competitor as
two defects. This gives intrinsic tests for an atom and proves that
distinct nearest points have distinct classes modulo twice the lattice.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Marked
open Matrix Finset
variable {I : Type*} [Fintype I] {D : Marked I} {x y : I → ℝ}

theorem Nearest.competitor (h : D.Nearest x) (y : I → ℝ) :
    (x - (y+y)) ⬝ᵥ (x - (y+y)) - x ⬝ᵥ x =
      2 * ((y ⬝ᵥ y - D.mark ⬝ᵥ y) + ((x-y) ⬝ᵥ (x-y) - D.mark ⬝ᵥ (x-y))) := by
  simp only [sub_dotProduct,add_dotProduct,dotProduct_add,dotProduct_sub,
    dotProduct_comm y x,h.2]
  ring

theorem Nearest.shortest (h : D.Nearest x) (hy : y ∈ D.lattice) :
    x ⬝ᵥ x ≤ (x-(y+y)) ⬝ᵥ (x-(y+y)) := by
  linarith [h.competitor y,D.support _ hy,D.support _ (D.lattice.sub_mem h.1 hy)]

theorem Nearest.tie (h : D.Nearest x) (hy : y ∈ D.lattice) :
    (x-(y+y)) ⬝ᵥ (x-(y+y)) = x ⬝ᵥ x ↔ D.Nearest y ∧ D.Nearest (x-y) := by
  have hm := D.lattice.sub_mem h.1 hy
  have h₁ := D.support _ hy
  have h₂ := D.support _ hm
  have he := h.competitor y
  constructor
  · intro e
    exact ⟨⟨hy,by linarith⟩,⟨hm,by linarith⟩⟩
  · intro h'
    linarith [h'.1.2,h'.2.2]

theorem Nearest.sum_iff (hx : D.Nearest x) (hy : D.Nearest y) :
    D.Nearest (x+y) ↔ x ⬝ᵥ y = 0 := by
  refine ⟨fun h => ?_,hx.add hy⟩
  have he := h.2
  rw [dotProduct_add,hx.2,hy.2,add_dotProduct,dotProduct_add,dotProduct_add,
    dotProduct_comm y x] at he
  linarith

theorem Nearest.same_class (hx : D.Nearest x) (hy : D.Nearest y)
    {z : I → ℝ} (hz : z ∈ D.lattice) (he : x = y + (z+z)) : x = y := by
  have hs := D.support _ (D.lattice.add_mem hy.1 hz)
  have h := hx.2
  rw [he] at h
  simp only [add_dotProduct,dotProduct_add,dotProduct_comm z y,hy.2] at h hs
  have hz0 : z ⬝ᵥ z = 0 := le_antisymm (by linarith) (sum_nonneg fun _ _ => mul_self_nonneg _)
  simpa [dotProduct_self_eq_zero.mp hz0] using he

def Indivisible (D : Marked I) (x : I → ℝ) :=
  x ≠ 0 ∧ ∀ a b, D.Nearest a → D.Nearest b → a+b = x → a = 0 ∨ b = 0

theorem atom_iff : D.Atom x ↔ D.Nearest x ∧ D.Indivisible x := by
  constructor
  · rintro ⟨h,hn,hc⟩
    refine ⟨h,hn,fun a b ha hb he => ?_⟩
    by_contra! hh
    have hn' : a ≠ x := by
      intro e
      apply hh.2
      rw [e] at he
      exact add_left_cancel (he.trans (add_zero _).symm)
    have hb' : x-a = b := by rw [← he,add_sub_cancel_left]
    have ht := (h.tie ha.1).mpr ⟨ha,hb'.symm ▸ hb⟩
    exact (hc a ha.1 hh.1 hn').ne ht.symm
  · rintro ⟨h,hn,hc⟩
    refine ⟨h,?_⟩
    by_contra hbad
    obtain ⟨a,b,ha,hb,_,he,ha',hb'⟩ := h.split hn hbad
    rcases hc a b ha hb he with e|e
    · rw [e,zero_add] at he
      exact hb'.ne (congrArg (fun x => x ⬝ᵥ x) he)
    · rw [e,add_zero] at he
      exact ha'.ne (congrArg (fun x => x ⬝ᵥ x) he)

end A57.Marked
end
