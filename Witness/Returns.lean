import Witness.Seed

/-!
# Following an exchange through the two signals

In the middle of the word we may skip any number of ordinary steps.
Only the exchange without a change of sign needs to be followed there.
-/
set_option autoImplicit false
namespace A57.Witness.Short
open Word Signals
variable {n : ℕ}

def Turn (d : Bool) (x y : ℤ × ℤ) : Prop :=
  y.1 = pm d * x.2 ∧ y.2 = pm d * x.1

theorem enter {x y : ℤ × ℤ} (hx : odd x) (hy : odd y) (a b : Bool)
    (h : ordered (advance true a b x.1 x.2) (advance true a b y.1 y.2).swap) :
    Turn (!b) x y := by
  unfold odd at hx hy
  cases a <;> cases b <;>
    simp only [ordered,advance,Prod.fst_swap,Prod.snd_swap,sq_eq_sq_iff_eq_or_eq_neg] at h <;>
    simp [Turn,sign,pm,beta] at h ⊢ <;> omega

set_option maxHeartbeats 2500000 in
theorem pass {x y : ℤ × ℤ} (hx : odd x) (hy : odd y) (a b c e d : Bool)
    (h : Turn d (advance false a b x.1 x.2) (advance false c e y.1 y.2)) :
    c = (b ^^ d) ∧ e = (a ^^ d) ∧ Turn (d && (a ^^ b)) x y := by
  unfold odd at hx hy
  cases a <;> cases b <;> cases c <;> cases e <;> cases d <;>
    simp [Turn,advance,sign,pm,beta] at h ⊢ <;> omega

/-- The low coordinates still in use after skipping the middle pairs. -/
structure Start (n : ℕ) where
  pair : Pair n
  positive : 3 ≤ n
  parity : pair.Odd
  bounded : pair.Bound (2^(n-1))
  origin : pair.val (zero n) = (1,1)
  anchor : Word n → Bool
  key : Word n → Bool
  low : Word n → Bool
  same : ∀ x y, related (pair.val x) (pair.val y) → key x = key y
  exact : ∀ x y, anchor x = anchor y → pair.val x = pair.val y → x = y
  reflect : ∀ x y, anchor x = anchor y → Turn false (pair.val x) (pair.val y) →
    low y = (low x ^^ key x) ∧ (key x = false → low x = false)
  place : Bool → Bool → Bool → Word n
  injective : ∀ a b c d e f, place a b c = place d e f → a = d ∧ b = e ∧ c = f
  at_zero : place false false false = zero n
  dual : ∀ x a b c, char x (place a b c) =
    sign (anchor x) a * sign (key x) b * sign (low x) c

namespace Start
variable (P : Start n)

def skip : Start (n+2) where
  pair := P.pair.step false
  positive := by have := P.positive; omega
  parity := Pair.parity _ _
  bounded := by
    intro x
    have e := (P.pair.growth false P.bounded) x
    rw [← pow_succ] at e
    have l : (2:ℤ)^(n-1+1) ≤ 2^(n+2-1) :=
      pow_le_pow_right₀ (by decide) (by omega)
    exact ⟨e.1.trans_le l,e.2.trans_le l⟩
  origin := by
    simp only [zero,Pair.value,P.origin]
    decide
  anchor | bit _ (bit _ x) => P.anchor x
  key | bit _ (bit _ x) => P.key x
  low | bit _ (bit _ x) => P.low x
  same := by
    intro x y
    cases x
    rename_i a x
    cases x
    rename_i b x
    cases y
    rename_i c y
    cases y
    rename_i e y
    intro h
    apply P.same x y
    exact (back (x := P.pair.val x) (y := P.pair.val y)
      (P.parity x) (P.parity y) a b c e h).2
  exact := by
    intro x y
    cases x
    rename_i a x
    cases x
    rename_i b x
    cases y
    rename_i c y
    cases y
    rename_i e y
    intro he h
    obtain ⟨rfl,rfl,ha⟩ := exact_back (x := P.pair.val x) (y := P.pair.val y)
      (P.parity x) (P.parity y) a b c e h
    rw [P.exact x y he ha]
  reflect := by
    intro x y
    cases x
    rename_i a x
    cases x
    rename_i b x
    cases y
    rename_i c y
    cases y
    rename_i e y
    intro he h
    exact P.reflect x y he (pass (x := P.pair.val x) (y := P.pair.val y)
      (P.parity x) (P.parity y) a b c e false h).2.2
  place a b c := bit false (bit false (P.place a b c))
  injective a b c d e f h := P.injective a b c d e f (Word.bit.inj (Word.bit.inj h).2).2
  at_zero := by rw [P.at_zero]; rfl
  dual := by
    intro x a b c
    cases x
    rename_i u x
    cases x
    rename_i v x
    simp [char,sign,P.dual]

end Start
end A57.Witness.Short
