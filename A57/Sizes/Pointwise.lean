import A57.Sizes.Counters
import A57.Sizes.MixingRank

/-!
# Binary specializations and simultaneous rank bounds
-/
set_option autoImplicit false
noncomputable section
namespace A57.Sizes
open Finset Matrix
open scoped Classical

open SpectralMixing SimpleGraph
variable {n : ℕ}

def bits (G : SimpleGraph (Fin n)) : Pair n → Bool :=
  fun p => decide (G.Adj p.val.1 p.val.2)

def draw (b : Pair n → Bool) : SimpleGraph (Fin n) where
  Adj i j := array (input b) i j = 1
  symm := ⟨by intro i j h; rw [symmetric]; exact h⟩
  loopless := ⟨fun i => by simp [array]⟩

theorem array_bits (G : SimpleGraph (Fin n)) :
    array (input (bits G)) = G.adjMatrix ℤ := by
  ext i j
  rcases lt_trichotomy i j with h|rfl|h
  · simp [array,input,bits,h,adjMatrix_apply]
  · simp [array,input,bits,adjMatrix_apply]
  · simp [array,input,bits,h,h.not_gt,adjMatrix_apply,adj_comm (G := G) j i]

def labelled (n : ℕ) : SimpleGraph (Fin n) ≃ (Pair n → Bool) where
  toFun := bits
  invFun := draw
  left_inv G := by
    ext i j
    simp [draw,array_bits,adjMatrix_apply]
  right_inv b := by
    funext e
    obtain ⟨⟨i,j⟩,h⟩ := e
    dsimp at h
    simp [bits,draw,array,input,h]

def Score (o : Fin n) (a b c : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  (cross (G.adjMatrix ℝ)).rank < a ∧
  (wide (G.adjMatrix ℝ)).rank < b ∧
  (anchored o (G.adjMatrix ℝ)).rank < c

theorem pass (o : Fin n) (a b c : ℕ) (G : SimpleGraph (Fin n)) :
    joint o a b c (input (labelled n G)) = 0 ↔ Score o a b c G := by
  let f := Int.castRingHom ℝ
  have he : (G.adjMatrix ℤ).map f = G.adjMatrix ℝ := by
    ext i j; by_cases h : G.Adj i j <;> simp [adjMatrix_apply,h]
  have hx : (cross (G.adjMatrix ℤ)).map f = cross (G.adjMatrix ℝ) := by
    rw [← he]
    ext i j
    simp [cross,apply_ite f]
  have hw : (wide (G.adjMatrix ℤ)).map f = wide (G.adjMatrix ℝ) := by
    ext i j
    cases j with
    | inl j => exact congrFun (congrFun hx i) j
    | inr j => simp [wide,append,marks,apply_ite f]
  have ha : (anchored o (G.adjMatrix ℤ)).map f = anchored o (G.adjMatrix ℝ) := by
    rw [← he]
    ext i j
    simp [anchored,apply_ite f]
  change joint o a b c (input (bits G)) = 0 ↔ _
  rw [joint,array_bits,add_eq_zero_iff_of_nonneg
    (add_nonneg (volume_int _ _) (volume_int _ _)) (volume_int _ _),
    add_eq_zero_iff_of_nonneg (volume_int _ _) (volume_int _ _),and_assoc,
    volume_int_zero,volume_int_zero,volume_int_zero,hx,hw,ha]
  rfl

end A57.Sizes
end
