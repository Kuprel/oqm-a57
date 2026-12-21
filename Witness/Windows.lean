import Witness.Beginnings

/-!
# Four coordinates retained through an arbitrary middle section

The last three ordinary pairs and the very first pair give two
four-bit words. The second may change in an exchange, but the possible
changes depend only on the first and the entering sign.
-/
set_option autoImplicit false
namespace A57.Witness.Short
open Word Signals
variable {m n : ℕ}

def change : {m : ℕ} → Bool → Word (m+1) → Word (m+1) → Word (m+1) → Prop
  | 0, d, bit k nil, bit y nil, bit z nil =>
      d = false → z = (y ^^ k) ∧ (k = false → y = false)
  | m+1, d, bit k x, bit y b, bit z c =>
      z = (y ^^ k ^^ d) ∧ @change m (d && k) x b c

structure Window (n m : ℕ) where
  pair : Pair n
  parity : pair.Odd
  origin : pair.val (zero n) = (1,1)
  anchor : Word n → Bool
  key : Word n → Word (m+1)
  low : Word n → Word (m+1)
  same : ∀ x y, related (pair.val x) (pair.val y) → key x = key y
  exact : ∀ x y, anchor x = anchor y → pair.val x = pair.val y → x = y
  reflect : ∀ x y d, anchor x = anchor y → Turn d (pair.val x) (pair.val y) →
    @change m d (key x) (low x) (low y)
  place : Bool → Word (m+1) → Word (m+1) → Word n
  injective : ∀ a b c d e f, place a b c = place d e f → a = d ∧ b = e ∧ c = f
  at_zero : place false (zero _) (zero _) = zero n
  dual : ∀ x a b c, char x (place a b c) =
    sign (anchor x) a * char (key x) b * char (low x) c

def Start.begin (P : Start n) : Window n 0 where
  pair := P.pair
  parity := P.parity
  origin := P.origin
  anchor := P.anchor
  key x := bit0 (P.key x)
  low x := bit0 (P.low x)
  same x y h := congrArg bit0 (P.same x y h)
  exact := P.exact
  reflect x y d he h := by
    change d = false → _
    rintro rfl
    exact P.reflect x y he h
  place | a, bit b nil, bit c nil => P.place a b c
  injective := by
    intro a b c d e f h
    cases b
    rename_i b w
    cases w
    cases c
    rename_i c w
    cases w
    cases e
    rename_i e w
    cases w
    cases f
    rename_i f w
    cases w
    obtain ⟨rfl,rfl,rfl⟩ := P.injective a b c d e f h
    exact ⟨rfl,rfl,rfl⟩
  at_zero := P.at_zero
  dual x a b c := by
    cases b
    rename_i b w
    cases w
    cases c
    rename_i c w
    cases w
    simpa only [bit0,char,mul_one] using P.dual x a b c

namespace Window
variable (W : Window n m)

def more : Window (n+2) (m+1) where
  pair := W.pair.step false
  parity := Pair.parity _ _
  origin := by simp only [zero,Pair.value,W.origin]; decide
  anchor | bit _ (bit _ x) => W.anchor x
  key | bit a (bit b x) => bit (a ^^ b) (W.key x)
  low | bit a (bit _ x) => bit a (W.low x)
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
    obtain ⟨hk,ht⟩ := back (x := W.pair.val x) (y := W.pair.val y)
      (W.parity x) (W.parity y) a b c e h
    exact congrArg₂ bit hk (W.same x y ht)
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
    obtain ⟨rfl,rfl,ha⟩ := exact_back (x := W.pair.val x) (y := W.pair.val y)
      (W.parity x) (W.parity y) a b c e h
    rw [W.exact x y he ha]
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
    intro d he h
    obtain ⟨rfl,rfl,turn⟩ := pass (x := W.pair.val x) (y := W.pair.val y)
      (W.parity x) (W.parity y) a b c e d h
    refine ⟨?_,W.reflect x y _ he turn⟩
    cases a <;> cases b <;> cases d <;> decide
  place | a, bit b x, bit c y => bit (b ^^ c) (bit b (W.place a x y))
  injective := by
    intro a b c d e f h
    cases b with | bit b x => cases c with | bit c y => cases e with | bit e u =>
      cases f with | bit f v =>
        obtain ⟨he,h⟩ := Word.bit.inj h
        obtain ⟨rfl,h'⟩ := Word.bit.inj h
        obtain ⟨rfl,rfl,rfl⟩ := W.injective a x y d u v h'
        have : c = f := by cases b <;> cases c <;> cases f <;> first | rfl | contradiction
        subst f
        exact ⟨rfl,rfl,rfl⟩
  at_zero := by
    change bit false (bit false (W.place false (zero _) (zero _))) = _
    rw [W.at_zero]
    rfl
  dual x a b c := by
    cases x
    rename_i u x
    cases x
    rename_i v x
    cases b
    rename_i b y
    cases c
    rename_i c z
    have aux : sign u (b ^^ c) * sign v b = sign (u ^^ v) b * sign u c := by
      cases u <;> cases v <;> cases b <;> cases c <;> decide
    simp only [char,W.dual]
    rw [← mul_assoc,aux]
    ring

end Window
end A57.Witness.Short
