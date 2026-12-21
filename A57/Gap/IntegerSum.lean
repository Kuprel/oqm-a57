import A57.Gap.Integers

/-!
# Grouping the integer modes

Each positive total discount belongs to the fixed list of odd shifts.
The argument also works with no integer energy left after deletion.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Signs
open Matrix Finset SpectralMixing A57.Order
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : Modes (G.adjMatrix ℝ)}
open A57.Gap

theorem odd_index {t : ℝ} (h : whole t) : ∃ j : ℕ, Odd j ∧ cost t = (j:ℝ)^2 := by
  obtain ⟨k,hk⟩ := odd_cost h
  refine ⟨2*k+1,⟨k,rfl⟩,?_⟩
  rw [hk,cost]
  push_cast
  rfl

namespace Sides
variable (S : Sides D) {i j f : V}

theorem integer_sum (hp : Positive D f) (hr : Repeats D) (d P : ℕ)
    (hm : P ≤ maximum d) :
    (∑ i ∈ S.singles f, ((P:ℝ) - S.bill (base d) (extra d) i)) ≤ integerLoss d P := by
  let t := S.singles f
  have h : ∀ i ∈ t, ∃ j : ℕ, Odd j ∧ cost (D.energy i) = (j:ℝ)^2 :=
    fun _ hi => odd_index (S.single_iff.mp hi).2
  choose! a ha using h
  let g := fun i => (P:ℝ) - S.bill (base d) (extra d) i
  let sub := fun j => t.filter fun i => a i = j
  have he : (∑ i ∈ t, g i) = ∑ j ∈ t.image a, ∑ i ∈ sub j, g i :=
    (sum_fiberwise_of_maps_to (g := a) (fun i hi => mem_image_of_mem a hi) g).symm
  change (∑ i ∈ t, g i) ≤ _
  rw [he]
  apply cover _ _ oddList (loss d P) (fun i j => i = j)
  · intro j hj hpos
    have ht : ∑ i ∈ sub j, g i ≤ loss d P j := by
      apply S.single_bill_le hp hr
      intro i hi
      obtain ⟨hi,hj⟩ := mem_filter.mp hi
      exact ⟨(S.single_iff.mp hi).2,by rw [← hj,(ha i hi).2]⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    refine ⟨a i,odd_member (ha i hi).1 hm ?_,rfl,ht⟩
    exact_mod_cast lt_of_lt_of_le hpos ht
  · exact fun _ _ _ _ _ e e' => e.trans e'.symm

end Sides
end A57.Signs
end
