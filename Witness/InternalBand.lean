import Witness.InternalShift
import Witness.Bands
import Witness.Pivots

/-!
# Combining the shifted blocks with the original internal graph
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset JointLift
namespace Many
variable {r u g m n b t : ℕ}

variable {K : Type} [Fintype K] [DecidableEq K]

namespace Route
variable {G : Grid K} (R : Route G r b)

namespace Book
variable {R} (D : R.Book n)

def tiles (z : Word (width b+n)) (x y : G.Label) :=
  ∑ j, ∑ c : R.Level j, G.tile c (D.trace j c z) x y

theorem no_tile {z : Word (width b+n)} (hz : (parts (width b) n z).1 = zero _)
    (x y : G.Label) : D.tiles z x y = 0 := by
  unfold tiles
  apply sum_eq_zero
  intro j _
  apply sum_eq_zero
  intro c _
  rw [D.away (fun h => D.nz _ (h.1.symm.trans hz)),G.tile_zero]

theorem bits (z : Word (width b+n)) (x y : G.Label) :
    D.tiles z x y = 0 ∨ D.tiles z x y = 1 := by
  let f := fun j (c : R.Level j) => G.tile c (D.trace j c z) x y
  have h (j) (c : R.Level j) (he : ¬D.pair j c (parts (width b) n z).1) : f j c = 0 := by
    unfold f
    rw [D.away he,G.tile_zero]
  rcases D.one f h with hn|⟨j,c,_,hc⟩
  · exact Or.inl hn
  · change ((∑ j, ∑ c, f j c) = 0 ∨ (∑ j, ∑ c, f j c) = 1)
    rw [hc]
    exact G.tile_binary c (D.at_most j c z) _ _

variable [Nonempty K]

theorem tile_sum (z : Word (width b+n)) (x i : G.Label) :
    (∑ y, D.tiles z x y * G.matrix.standard.U y i) =
      G.matrix.standard.U x i * (↑(∑ j, D.insideValue i j z):ℝ) := by
  unfold tiles
  simp only [sum_mul]
  rw [sum_comm,Int.cast_sum,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [sum_comm,insideValue,Int.cast_sum,mul_sum]
  apply sum_congr rfl
  intro c _
  exact G.tile_action ⟨_,R.member j⟩ _ _ _ _

theorem internal {E : Word (width b+n) → ℤ} (hb : Pivots.Binary E) (hz : E (zero _) = 0)
    (hc : ∀ z, (parts (width b) n z).1 ≠ zero n → E z = 0) :
    ∃ B : Band G.matrix (width b+n), (∀ i, B.raw (zero _) i i = 0) ∧
      ∀ u i, B.value u i = fourier E u + D.shift u i := by
  let B : Band G.matrix (width b+n) := {
    raw := fun z => .of (fun x y => (if x = y then (E z:ℝ) else 0) + D.tiles z x y)
    binary := by
      intro z x y
      by_cases h : (parts (width b) n z).1 = zero n
      · rcases hb z with e|e <;> by_cases hi : x = y <;> simp [hi,e,D.no_tile h]
      · simpa [hc z h] using D.bits z x y
    symmetric := by
      intro z x y
      simp only [Matrix.of_apply,eq_comm (a := x),tiles,G.tile_symmetric _ _ x y]
    coeff := fun i z => E z + ∑ j, D.insideValue i j z
    action := by
      intro z x i
      simp only [Matrix.of_apply,add_mul,sum_add_distrib,ite_mul,zero_mul,sum_ite_eq,
        mem_univ,↓reduceIte,D.tile_sum,Int.cast_add]
      ring }
  refine ⟨B,?_,?_⟩
  · intro i
    simp [B,hz,D.no_tile (z := zero _) (by simp)]
  · intro u i
    simp only [B,Band.value,W.add,W.sum,D.layer,shift,totalValue,mul_zero,add_zero]

end Book

end Route

end Many
end A57.Witness
end
