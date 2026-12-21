import Witness.Quarters

/-!
# Eigenvalues for the signed replacements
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

def atPoint (f : Word (n+span b) → ℤ) (z : Word (n+span b)) (j : Fin r) (c : R.Level j) :=
  D.patch f j c z

variable [Nonempty K]

theorem between (d : G.Label) (f : Word (n+span b) → ℤ) (z : Word (n+span b))
    (j : Fin r) (x i : G.Label) :
    (∑ y, (∑ c : R.Level j, (D.patch f j c z:ℝ) * G.change d c x y) * G.matrix.standard.U y i) =
      G.matrix.standard.U x i * R.size j * (R.adjust d (D.atPoint f z) j (R.view j i):ℝ) := by
  simp only [sum_mul]
  rw [sum_comm]
  simp only [mul_assoc,← mul_sum,G.change_action]
  have hg := R.geometry j d i (D.atPoint f z j)
  rw [adjust,Int.cast_sub,apply_ite Int.cast,Int.cast_zero,← hg,mul_sum,mul_sum]
  apply sum_congr rfl
  intro c _
  unfold atPoint view size
  ring

theorem corrected (d : G.Label) (f : Word (n+span b) → ℤ) (z : Word (n+span b))
    (x i : G.Label) :
    (∑ y, D.correction d f z x y * G.matrix.standard.U y i) =
      G.matrix.standard.U x i *
        (↑(∑ j, (R.size j:ℤ)*R.adjust d (D.atPoint f z) j (R.view j i)):ℝ) := by
  unfold correction
  simp_rw [sum_mul (s := (univ : Finset (Fin r)))]
  rw [sum_comm]
  simp only [D.between,Int.cast_sum,Int.cast_mul,Int.cast_natCast,mul_sum,mul_assoc]

def response (d : G.Label) (f : Word (n+span b) → ℤ) (i : G.Label) (z : Word (n+span b)) :=
  f z - 2*R.tax d (f z) (D.atPoint f z) i

theorem action (d : G.Label) (f : Word (n+span b) → ℤ) (z : Word (n+span b)) (x i : G.Label) :
    (∑ y, D.pattern d f z x y * G.matrix.standard.U y i) =
      G.matrix.standard.U x i * (2 * (D.response d f i z : ℝ)) := by
  have he := congrArg (fun t : ℤ => (t:ℝ)) (R.four_tax d (f z) (D.atPoint f z) i)
  simp only [totalValue,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat] at he
  simp only [pattern,sub_mul,sum_sub_distrib,D.corrected,mul_assoc,← mul_sum,G.mirror_action,
    response,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
  by_cases h : d = i
  · simp only [h,↓reduceIte] at he ⊢
    rw [eq_sub_of_add_eq he.symm]
    ring
  · simp only [h,↓reduceIte,Int.cast_zero,mul_zero,add_zero] at he ⊢
    rw [← he]
    ring

def signed (d : G.Label) (f : Word (n+span b) → ℤ) (h : ∀ z, |f z| = 1) : Stencil G (n+span b) where
  raw := D.pattern d f
  signs := D.pattern_abs d f h
  symm := D.pattern_symm d f
  coeff := D.response d f
  acts := D.action d f

end Book

end Route

end Many
end A57.Witness
end
