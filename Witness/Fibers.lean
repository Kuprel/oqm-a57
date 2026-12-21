import Witness.Presence
import Witness.Signals
import Witness.Placement

/-!
# Restrictions of the recursive signs away from the origin
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset
namespace JointLift
variable {n b l t : ℕ}

open Tiles Signals

/-- A recursive pair, starting from a seed of length three or four. -/
inductive Chain : {m : ℕ} → Pair m → Prop
  | base {m : ℕ} {P : Pair m} (small : m ≤ 4) (bound : P.Bound (2^(m/2+1))) : Chain P
  | step {m : ℕ} {P : Pair m} (prev : Chain P) (s : Bool) : Chain (P.step s)

theorem Chain.tight {P : Pair n} (hc : Chain P) : P.Bound (2^(n/2+1)) := by
  induction hc with
  | base _ h => exact h
  | @step m P _ s ih =>
    rw [show (m+2)/2+1 = m/2+1+1 by omega,pow_succ]
    exact P.growth s ih

def Fiber (n l : ℕ) (f : Word (n+2*l) → ℤ) :=
  ∀ z, z ≠ zero n → ∃ a : ℤ, |a| = 1 ∧ ∀ x, f (join x z) = a * bent l x

theorem length_zero {f : Word n → ℤ} (h : ∀ z, |f z| = 1) : Fiber n 0 f := by
  intro z _
  refine ⟨f z,h z,?_⟩
  intro x
  change Word 0 at x
  cases x
  simp [bent,join]

theorem next_fiber {f : Word (n+2*l) → ℤ} (h : Fiber n l f) (c d : Bool) :
    Fiber n (l+1) (Signals.reverse f c d) := by
  intro z hz
  obtain ⟨a,ha,hx⟩ := h z hz
  refine ⟨a,ha,?_⟩
  intro x
  change Word (2*l+2) at x
  cases x
  rename_i i x
  cases x
  rename_i j x
  have hn : join x z ≠ zero (n+2*l) := by
    intro he
    have h₁ := congrArg (parts n (2*l)) he
    simp at h₁
    exact hz h₁.2
  have he : bit i (bit j (join x z)) ≠ bit c (bit d (zero _)) :=
    fun e => hn (Word.bit.inj (Word.bit.inj e).2).2
  change Signals.reverse f c d (bit i (bit j (join x z))) = _
  rw [Signals.reverse,if_neg he,Signals.tensor,hx]
  cases i <;> cases j <;> simp [sign,bent,stack]

theorem Chain.fibers (n l : ℕ) (hn : 4 ≤ n) {P : Pair (n+2*l)} (hc : Chain P) :
    Fiber n l P.S ∧ Fiber n l P.T := by
  induction l with
  | zero =>
    exact ⟨length_zero (fun z => (P.sgn z).1),length_zero (fun z => (P.sgn z).2)⟩
  | succ l ih =>
    change Pair (n+2*l+2) at P
    cases hc with
    | base h _ => omega
    | step h s =>
      obtain ⟨hS,hT⟩ := ih h
      exact ⟨next_fiber hS true false,next_fiber hT s true⟩

end JointLift
end A57.Witness
end
