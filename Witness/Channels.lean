import Witness.Allocation
import Witness.Normalized

/-!
# Recovering the original signals modulo a quarter of the Hadamard order
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset
namespace JointLift
variable {n b l t : ℕ}

open Signals
variable {I : Type} [Fintype I] [DecidableEq I] {H : Hadamard I} {P : Pair n}
variable {K x y a b' : ℤ}

theorem small_equal (hx : 2*|x| < K) (hy : 2*|y| < K)
    (he : x-K*a = y-K*b') : x = y ∧ a = b' := by
  have hx₁ : 2*x < K ∧ -2*x < K := by rw [abs_eq_max_neg] at hx; omega
  have hy₁ : 2*y < K ∧ -2*y < K := by rw [abs_eq_max_neg] at hy; omega
  by_cases h : a < b'
  · nlinarith [mul_le_mul_of_nonneg_left (show a+1 ≤ b' by omega) (show 0 ≤ K by omega)]
  by_cases h' : b' < a
  · nlinarith [mul_le_mul_of_nonneg_left (show b'+1 ≤ a by omega) (show 0 ≤ K by omega)]
  have : a = b' := by omega
  subst a
  exact ⟨by omega,rfl⟩

theorem reduced (hx : 2*|x| < K) (hy : 2*|y| < K)
    (he : (x-K*a)^2 = (y-K*b')^2) : x^2 = y^2 ∧ a^2 = b'^2 := by
  rw [sq_eq_sq_iff_eq_or_eq_neg] at he
  rcases he with he|he
  · obtain ⟨rfl,rfl⟩ := small_equal hx hy he
    exact ⟨rfl,rfl⟩
  · have hn : 2*|-y| < K := by simpa using hy
    have eq : x-K*a = -y-K*(-b') := by linarith
    obtain ⟨rfl,rfl⟩ := small_equal hx hn eq
    simp

/-- The two assignments need not have the same fibers. The factor K is
one quarter of the order, including its odd part. -/
structure Channels (H : Hadamard I) (P : Pair n) where
  K : ℤ
  size : (H.q:ℤ) = 2*K
  even : 2 ∣ K
  left : Word n → I
  right : Word n → I
  omitS : ∀ x, left x ≠ H.unit
  omitT : ∀ x, right x ≠ H.unit
  small : ∀ q, 2*|(P.val q).1| < K ∧ 2*|(P.val q).2| < K
  capS : ∀ i q, 2*|weight P.S left i q| < 2^n
  capT : ∀ i q, 2*|weight P.T right i q| < 2^n

namespace Channels
variable (R : Channels H P)

def values (q : Word n) (i : I) : ℤ × ℤ :=
  ((P.val q).1-R.K*weight P.S R.left i q,
   (P.val q).2-R.K*weight P.T R.right i q)

theorem pos : 0 < R.K := by
  have := R.size
  have := H.positive
  omega

theorem unchanged (q : Word n) : R.values q H.unit = P.val q := by
  simp [values,omitted P.S R.omitS,omitted P.T R.omitT]

theorem parity (hp : P.Odd) (q : Word n) (i : I) : odd (R.values q i) := by
  obtain ⟨z,hz⟩ := R.even
  obtain ⟨hx,hy⟩ := hp q
  simp only [odd,values,hz,mul_assoc]
  omega

theorem original {q u : Word n} {i j : I} (he : ordered (R.values q i) (R.values u j)) :
    ordered (P.val q) (P.val u) :=
  ⟨(reduced (R.small q).1 (R.small u).1 he.1).1,(reduced (R.small q).2 (R.small u).2 he.2).1⟩

theorem underlying {q u : Word n} {i j : I} (he : unordered (R.values q i) (R.values u j)) :
    unordered (P.val q) (P.val u) := by
  rcases he with he|he
  · exact Or.inl (R.original he)
  · exact Or.inr ⟨(reduced (R.small q).1 (R.small u).2 he.1).1,
      (reduced (R.small q).2 (R.small u).1 he.2).1⟩

theorem recover {q : Word n} {i j : I} (he : ordered (R.values q i) (R.values q j)) :
    |weight P.S R.left i q| = |weight P.S R.left j q| ∧
    |weight P.T R.right i q| = |weight P.T R.right j q| := by
  rw [abs_eq_abs,abs_eq_abs,← sq_eq_sq_iff_eq_or_eq_neg,← sq_eq_sq_iff_eq_or_eq_neg]
  exact ⟨(reduced (R.small q).1 (R.small q).1 he.1).2,(reduced (R.small q).2 (R.small q).2 he.2).2⟩

end Channels

end JointLift
end A57.Witness
end
