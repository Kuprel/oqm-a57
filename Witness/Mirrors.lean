import Witness.TensorAction

/-!
# Replacing one column inside equal-coordinate blocks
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

def full (d x y : G.Label) := G.atom (G.cut univ d) x y

theorem full_entry (d x y : G.Label) :
    G.full d x y = G.basis x d * G.basis y d := by
  unfold full atom basis
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  simp only [localEntry,mem_univ,↓reduceIte,G.extend_at _ (mem_univ i),cut]

theorem full_abs (d x y : G.Label) : |G.full d x y| = 1 := by
  rw [G.full_entry,abs_mul,G.entry,G.entry,one_mul]

theorem coincide (d x y : G.Label) (h : G.support s x y = 1) :
    G.atom (G.cut s d) x y = G.full d x y := by
  rw [G.full_entry,basis,basis,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases hi : i ∈ s
  · simp only [localEntry,hi,↓reduceIte,G.extend_at _ hi,cut]
  · have he : x i = y i := by
      by_contra hh
      have hz : G.support s x y = 0 := by
        apply prod_eq_zero (mem_univ i)
        simp [localEntry,hi,hh]
      exact zero_ne_one (hz.symm.trans h)
    rcases (G.M i).entry (y i) (d i) with ht|ht <;> simp [localEntry,hi,he,ht]

def mirror (d x y : G.Label) := (if x = y then (2:ℝ) else 0) - G.full d x y

def change (d : G.Label) (c : G.Node s) (x y : G.Label) :=
  G.atom c x y - G.atom (G.cut s d) x y

theorem reflect (d x y : G.Label) : |G.mirror d x y| = 1 := by
  by_cases he : x = y
  · subst y
    norm_num [mirror,full,G.diagonal]
  · simp [mirror,he,G.full_abs]

theorem changed (d : G.Label) (c : G.Node s) (x y : G.Label) :
    |G.mirror d x y - G.change d c x y| = 1 := by
  by_cases he : x = y
  · subst y
    simp [change,G.diagonal,G.reflect]
  rcases G.possibilities c x y with ⟨h,hz⟩|⟨h,_⟩
  · have ht := abs_eq_zero.mp ((G.absolute (G.cut s d) x y).trans h)
    simp [change,hz,ht,G.reflect]
  · rw [mirror,change,G.coincide d x y h,if_neg he]
    rw [show (0:ℝ) - G.full d x y - (G.atom c x y - G.full d x y) = -G.atom c x y by ring,
      abs_neg,G.absolute,h]

variable [Nonempty K]

theorem full_action (d x i : G.Label) :
    (∑ y, G.full d x y * G.matrix.standard.U y i) =
      G.matrix.standard.U x i * G.volume univ * (if d = i then (1:ℝ) else 0) := by
  have hi : G.cut univ d = G.cut univ i ↔ d = i := by
    refine ⟨fun h => ?_,fun e => by rw [e]⟩
    funext k
    exact congrFun h ⟨k,mem_univ k⟩
  simp only [full,G.action,hi]

theorem mirror_action (d x i : G.Label) :
    (∑ y, G.mirror d x y * G.matrix.standard.U y i) =
      G.matrix.standard.U x i * (2 - G.volume univ * (if d = i then (1:ℝ) else 0)) := by
  simp only [mirror,sub_mul,sum_sub_distrib,ite_mul,zero_mul,sum_ite_eq,mem_univ,↓reduceIte,G.full_action]
  ring

theorem change_action (d : G.Label) (c : G.Node s) (x i : G.Label) :
    (∑ y, G.change d c x y * G.matrix.standard.U y i) =
      G.matrix.standard.U x i * G.volume s *
        ((if c = G.cut s i then (1:ℝ) else 0) - if G.cut s d = G.cut s i then 1 else 0) := by
  simp only [change,sub_mul,sum_sub_distrib,G.action,mul_sub]

end Grid

end Many
end A57.Witness
end
