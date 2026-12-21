import Witness.TensorAction

/-!
# Binary matrices supported on one set of coordinates
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset JointLift
namespace Many
variable {r u g m n b t : ℕ}

variable {K : Type} [Fintype K] [DecidableEq K]

namespace Grid
variable (G : Grid K) {s : Finset K}

def tile (c : G.Node s) (w : ℤ) (x y : G.Label) :=
  ((|w|:ℤ) * G.support s x y + (w:ℝ) * G.atom c x y) / 2

theorem tile_binary (c : G.Node s) {w : ℤ} (hw : |w| = 0 ∨ |w| = 1) (x y : G.Label) :
    G.tile c w x y = 0 ∨ G.tile c w x y = 1 := by
  have hw' : w = 0 ∨ w = 1 ∨ w = -1 := by rw [abs_eq_max_neg] at hw; omega
  rcases G.possibilities c x y with ⟨hs,ha⟩|⟨hs,ha|ha⟩ <;>
    rcases hw' with rfl|rfl|rfl <;> norm_num [tile,hs,ha]

theorem tile_symmetric (c : G.Node s) (w : ℤ) (x y : G.Label) :
    G.tile c w x y = G.tile c w y x := by
  simp only [tile,support,G.symmetric _ x y]

theorem tile_zero (c : G.Node s) (x y : G.Label) : G.tile c 0 x y = 0 := by simp [tile]

def tileValue (c : G.Node s) (w : ℤ) (i : G.Label) :=
  ((G.volume s:ℤ)/2) * ((if c = G.cut s i then w else 0) +
    (if G.cut s G.unit = G.cut s i then |w| else 0))

variable [Nonempty K]
theorem tile_action (hs : s.Nonempty) (c : G.Node s) (w : ℤ) (x i : G.Label) :
    (∑ y, G.tile c w x y * G.matrix.standard.U y i) =
      G.matrix.standard.U x i * (G.tileValue c w i:ℝ) := by
  have hv : 2*((((G.volume s:ℤ)/2):ℤ):ℝ) = G.volume s := by
    exact_mod_cast (show 2*((G.volume s:ℤ)/2) = G.volume s by have := G.divides hs; omega)
  simp only [tile,support,div_mul_eq_mul_div,← sum_div,add_mul,sum_add_distrib,
    mul_assoc,← mul_sum,G.action,tileValue,Int.cast_mul,Int.cast_add]
  rw [← hv]
  by_cases h : c = G.cut s i <;> by_cases h' : G.cut s G.unit = G.cut s i <;>
    simp only [h,h',↓reduceIte,Int.cast_zero] <;> ring

end Grid

end Many
end A57.Witness
end
