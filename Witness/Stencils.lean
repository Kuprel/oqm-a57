import Witness.Mirrors
import Witness.Locations

/-!
# Signed blocks over a tensor basis
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset JointLift
namespace Many
variable {r u g m n b t : ℕ}

variable {K : Type} [Fintype K] [DecidableEq K]

open Matrix
variable [Nonempty K]

/-- The eigenvalue is twice the recorded integer. -/
structure Stencil (G : Grid K) (m : ℕ) where
  raw : Word m → G.Label → G.Label → ℝ
  signs : ∀ z x y, |raw z x y| = 1
  symm : ∀ z x y, raw z x y = raw z y x
  coeff : G.Label → Word m → ℤ
  acts : ∀ z x i, (∑ y, raw z x y * G.matrix.standard.U y i) =
    G.matrix.standard.U x i * (2 * (coeff i z : ℝ))

namespace Route.Book
variable {G : Grid K} {R : Route G r b} (D : R.Book n)

def correction (d : G.Label) (f : Word (n+span b) → ℤ) (z : Word (n+span b)) (x y : G.Label) :=
  ∑ j, ∑ c : R.Level j, (D.patch f j c z : ℝ) * G.change d c x y

def pattern (d : G.Label) (f : Word (n+span b) → ℤ) (z : Word (n+span b)) (x y : G.Label) :=
  (f z:ℝ) * G.mirror d x y - D.correction d f z x y

omit [Nonempty K] in
theorem pattern_abs (d : G.Label) (f : Word (n+span b) → ℤ) (h : ∀ z, |f z| = 1)
    (z : Word (n+span b)) (x y : G.Label) : |D.pattern d f z x y| = 1 := by
  have he : |(f z:ℝ)| = 1 := by exact_mod_cast h z
  let a := (parts n (span b) z).2
  let L := fun j (c : R.Level j) => (D.patch f j c z : ℝ) * G.change d c x y
  have ht (j) (c : R.Level j) (hc : ¬D.pair j c a) : L j c = 0 := by
    simp only [pair] at hc
    unfold L patch
    simp only
    split
    · rename_i hh
      exact (hc ⟨hh.1,hh.2.1⟩).elim
    · simp
  unfold pattern correction
  rcases D.one L ht with hz|⟨j,c,_,hc⟩
  · rw [hz,sub_zero,abs_mul,he,G.reflect,one_mul]
  · rw [hc]
    simp only [L,patch]
    split
    · rw [← mul_sub,abs_mul,he,G.changed,one_mul]
    · simp [abs_mul,he,G.reflect]

omit [Nonempty K] in
theorem pattern_symm (d : G.Label) (f : Word (n+span b) → ℤ)
    (z : Word (n+span b)) (x y : G.Label) : D.pattern d f z x y = D.pattern d f z y x := by
  simp only [pattern,correction,Grid.mirror,Grid.full,Grid.change,eq_comm (a := x),
    G.symmetric _ x y]

end Route.Book

end Many
end A57.Witness
end
