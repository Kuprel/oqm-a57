import Witness.Returns

/-!
# Two beginnings for the recursion

The one-bit start gives odd exponents. Tensoring from a two-bit
bent sign and a character supplies all the intervening exponents.
-/
set_option autoImplicit false
namespace A57.Witness.Short
open Word Signals

def double : Pair 2 where
  S | bit e (bit z nil) => sign e z
  T | bit _ (bit z nil) => pm z
  val | bit e (bit z nil) => (sign e z, if !e && z then 2 else 0)
  sgn := by decide +kernel
  origin := by decide
  sum := by decide +kernel

def singleStart : Start 3 where
  pair := initial.step true
  positive := by decide
  parity := Pair.parity _ _
  bounded := early_bound 0
  origin := by decide
  anchor | bit _ (bit _ (bit e nil)) => e
  key | bit _ (bit b _) => b
  low | bit a (bit _ (bit e nil)) => a ^^ e
  same := by unfold related; decide +kernel
  exact := by decide +kernel
  reflect := by unfold Turn; decide +kernel
  place a b c := bit c (bit b (bit0 (a ^^ c)))
  injective := by decide +kernel
  at_zero := by decide
  dual := by decide +kernel

def doubleStart : Start 4 where
  pair := double.step true
  positive := by decide
  parity := Pair.parity _ _
  bounded := by unfold Pair.Bound; decide +kernel
  origin := by decide
  anchor | bit _ (bit _ (bit e _)) => e
  key | bit _ (bit b _) => b
  low | bit a (bit _ (bit _ (bit z nil))) => a ^^ z
  same := by unfold related; decide +kernel
  exact := by decide +kernel
  reflect := by unfold Turn; decide +kernel
  place a b c := bit c (bit b (bit a (bit0 c)))
  injective := by decide +kernel
  at_zero := by decide
  dual := by decide +kernel

end A57.Witness.Short
