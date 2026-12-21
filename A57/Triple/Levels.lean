import A57.Triple.Distance

/-!
# Three distinct levels and the amplitudes of a conjugate pair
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

open A57.Peak

def amp (i : V) (t : D.L) := D.Q (pick D.h t) i
def sg (i u : V) := sign D.h i u

theorem pm (i u : V) : D.sg i u = 1 ∨ D.sg i u = -1 := plus_minus _ _ _

theorem signed_amp (hi : j ∈ D.orbit i) (u : V) :
    D.Q u j = D.sg i u * D.amp j (index D.h u) := by
  simp only [amp,sg,Q,point_mul]
  rw [signed_block D.h (D.mem.mp hi) u]
  ring

theorem decode (i u : V) :
    D.Q u i = D.sg i u * D.amp i (index D.h u) := D.signed_amp (D.refl i) u

theorem square (i u : V) : D.Q u i ^ 2 = D.amp i (index D.h u) ^ 2 := by
  rw [D.decode i u]
  rcases D.pm i u with e|e <;> simp [e]

theorem amplitude (i : V) (t : D.L) : D.amp (D.mate i) t = 0 ↔ D.amp i t = 0 := by
  have he := (D.code.blocks_iff i _).mp (D.match_block i) (qpoint D.h (pick D.h t))
  change D.code.point (pick D.h t) i = 0 ↔ D.code.point (pick D.h t) (D.mate i) = 0 at he
  simp only [amp,Q,point_mul,mul_eq_zero,D.code.nz,false_or,he]

theorem norm (i : V) :
    ∑ t : D.L, (size D.h t:ℝ) * D.amp i t ^ 2 = 1 := by
  rw [← normalized D.code i,← total D.h]
  refine sum_congr rfl fun t _ => ?_
  have he (u) (hu : u ∈ group D.h t) : D.code.frame u i ^ 2 = D.amp i t ^ 2 := by
    change D.Q u i ^ 2 = _
    rw [D.square,(Peak.member D.h).mp hu]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul]
  rfl

theorem sum_three {R : Type*} [AddCommMonoid R] {a b c : D.L}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (f : D.L → R) :
    ∑ t, f t = f a + f b + f c := by
  have he : ({a,b,c} : Finset D.L) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ,D.count,card_insert_of_notMem (by simp [hab,hac]),card_pair hbc]
  rw [← he,sum_insert (by simp [hab,hac]),sum_pair hbc,add_assoc]

theorem third {a b : D.L} (hab : a ≠ b) : ∃ c : D.L, c ≠ a ∧ c ≠ b := by
  have he : ({a,b} : Finset D.L).card < (univ : Finset D.L).card := by
    rw [card_pair hab,card_univ,D.count]
    decide
  obtain ⟨c,_,hc⟩ := exists_mem_notMem_of_card_lt_card he
  exact ⟨c,by simpa using hc⟩

theorem triple {a b c : D.L} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (l : D.L) :
    l = a ∨ l = b ∨ l = c := by
  have he : ({a,b,c} : Finset D.L) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ,D.count,card_insert_of_notMem (by simp [hab,hac]),card_pair hbc]
  simpa using (show l ∈ ({a,b,c} : Finset D.L) by rw [he]; exact mem_univ _)

end Frame

end A57.Triple
end
