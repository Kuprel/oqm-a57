import A57.Triple.Cut

/-!
# Pairwise orthogonality in the three levels
-/
set_option autoImplicit false
noncomputable section
namespace A57.Triple
open Finset Matrix
open scoped Classical

open SpectralMixing A57.Order A57.Order.RootCode A57.Peak
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace Frame
variable (D : Frame G) {i j k : V}

def overlap (i j : V) (t : D.L) := ∑ u ∈ group D.h t, D.sg i u * D.sg j u

theorem overlap_ne (i j : V) {a : D.L} (ha : ¬Even (size D.h a)) :
    (D.overlap i j a : ℝ) ≠ 0 := by
  intro he
  apply ha
  refine even_signs (group D.h a) (fun u => D.sg i u * D.sg j u) (fun u => ?_)
    (by exact_mod_cast (show (D.overlap i j a : ℤ) = 0 by exact_mod_cast he))
  rcases D.pm i u with e|e <;> rcases D.pm j u with f|f <;> simp [e,f]

theorem factor {r s : V} (hr : r ∈ D.orbit i) (hs : s ∈ D.orbit j) (a : D.L) :
    ∑ u ∈ group D.h a, D.Q u r * D.Q u s =
    (D.overlap i j a:ℝ) * D.amp r a * D.amp s a := by
  rw [overlap,Int.cast_sum,Finset.sum_mul,Finset.sum_mul]
  refine sum_congr rfl fun u hu => ?_
  rw [D.signed_amp hr,D.signed_amp hs,(Peak.member D.h).mp hu,Int.cast_mul]
  ring

theorem orthogonal (hn : D.code.block i ≠ D.code.block j)
    {r s : V} (hr : r ∈ D.orbit i) (hs : s ∈ D.orbit j) :
    ∑ a : D.L, (D.overlap i j a:ℝ) * D.amp r a * D.amp s a = 0 := by
  have hne : r ≠ s := fun h => hn ((D.mem.mp hr).trans
    ((congrArg _ h).trans (D.mem.mp hs).symm))
  simp only [← D.factor hr hs,total,D.perp hne]

theorem partial_overlap (hn : D.code.block i ≠ D.code.block j)
    {a b c : D.L} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {r : V} (hr : r ∈ D.orbit i) :
    (D.overlap i j a:ℝ) * D.amp r a * D.wedge j a c +
    (D.overlap i j b:ℝ) * D.amp r b * D.wedge j b c = 0 := by
  have ht := D.orthogonal hn hr (D.refl j)
  have hu := D.orthogonal hn hr (D.within j)
  rw [D.sum_three hab hac hbc] at ht hu
  unfold wedge
  linear_combination D.amp (D.mate j) c * ht - D.amp j c * hu

theorem vanish (hn : D.code.block i ≠ D.code.block j)
    {a b c : D.L} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : ¬Even (size D.h a)) (hj : D.wedge j a c ≠ 0) : D.wedge i a b = 0 := by
  have ht := D.partial_overlap hn hab hac hbc (D.refl i)
  have hu := D.partial_overlap hn hab hac hbc (D.within i)
  apply mul_left_cancel₀ (mul_ne_zero (D.overlap_ne i j ha) hj)
  rw [mul_zero]
  unfold wedge
  unfold wedge at ht hu
  linear_combination D.amp (D.mate i) b * ht - D.amp i b * hu

theorem align (hn : D.code.block i ≠ D.code.block j)
    {a c : D.L} (ha : ¬Even (size D.h a)) (hi : D.amp i a ≠ 0)
    (hj : D.wedge j a c ≠ 0) : D.cut i c := by
  have hac : a ≠ c := by intro e; exact hj (e ▸ D.wedge_self j a)
  refine ⟨_,fun l hl => D.proportional hi ?_⟩
  by_cases he : a = l
  · rw [he,D.wedge_self]
  exact D.vanish hn he hac hl ha hj

end Frame

end A57.Triple
end
