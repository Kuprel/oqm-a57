import A57.Sizes.Rounding

/-!
# An arithmetic zero count using one evaluation
-/
set_option autoImplicit false
noncomputable section
namespace A57.Sizes
open Finset Matrix
open scoped Classical

variable {E : Type*} [Fintype E]

def width (E : Type*) [Fintype E] (k h : ℕ) := k * length E h

def base (E : Type*) [Fintype E] (k h : ℕ) : ℤ :=
  2 * (((h : ℤ)+1+h)^length E h) * mass E (width E k h) + 2

/-- Here y will be the value of the expression at a single integer vector. -/
def zeros (p : E → ℕ) (k h : ℕ) (y : ℤ) : ℤ :=
  let d := width E k h
  let R := base E k h
  Window.read R (target p d)
    ((((h:ℤ)+1-y)^length E h) * filterNumber p R d) / ((h:ℤ)+1)^length E h

def atPoint (p : E → ℕ) (k h : ℕ) := sample p (base E k h) (width E k h)

theorem base_gt (E : Type*) [Fintype E] (k h : ℕ) : 1 < base E k h := by
  unfold base
  have hp : 0 ≤ 2 * (((h:ℤ)+1+h)^length E h) * mass E (width E k h) := by positivity
  omega

variable [DecidableEq E]
theorem zeros_eq {k h : ℕ} {p : E → ℕ} (hp : Function.Injective p) {f : Fn E}
    (hf : Bound k h f) (hz : ∀ b, 0 ≤ f (input b)) :
    zeros p k h (f (atPoint p k h)) =
      ((univ.filter fun b => f (input b) = 0).card : ℤ) := by
  have hc : Bound k (h+1) (E := E) (fun _ => (h:ℤ)+1) := by
    have he : ((h:ℤ)+1).natAbs = h+1 := by omega
    exact (Bound.const _).raise (Nat.zero_le k) he.le
  have hw := (hc.sub hf).pow (length E h)
  have hel : 2 * (↑((h+1+h)^length E h : ℕ) : ℤ) * mass E (width E k h) <
      base E k h := by
    unfold base
    push_cast
    omega
  have ht : collect p (base E k h) (width E k h) (weight h f) = total (weight h f) :=
    collect_eq hp (base_gt E k h) hw hel (weight_nonneg hf)
  change collect p (base E k h) (width E k h) (weight h f) /
    ((h:ℤ)+1)^length E h = _
  rw [ht,weight_count hf hz]

end A57.Sizes
end
