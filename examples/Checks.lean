import Mathlib.Tactic.NormNum

/-!
An independent integer-indexed check of the four-bit permutation on
page 22. The main proof in Witness/Exchange.lean uses recursive words.
-/
set_option autoImplicit false
namespace BoundaryChecks

/-- Record one change at each of the top three steps. An incoming minus
sign at the bottom permits either value for the change of the low bit. -/
def exchange (k v p : Nat) : Bool :=
  let initial := (1-v, 0)
  let final := ([3,2,1] : List Nat).foldl (fun (state : Nat × Nat) i =>
    let bit := k / 2^i % 2
    let delta := (bit + state.1) % 2
    (state.1 * bit, (state.2 + delta * (p / 2^i % 2)) % 2)) initial
  let x := k ^^^ (8*v)
  let bottom := if final.1 == 0 then [k % 2] else [0,1]
  (x != 0 || (final.1 == 0 && k % 2 == 0)) &&
    bottom.all (fun b => (final.2 + b * p) % 2 == 0)

def works (values : List Nat) : Bool :=
  values.length == 16 && values.eraseDups.length == values.length &&
  values.all (· < 16) && (List.range 16).all fun k =>
    [0,1].all fun v =>
      let x := k ^^^ (8*v)
      exchange k v (values[x]?.getD 0)

theorem four : works [4,2,15,3,12,5,13,9,8,10,0,11,1,7,14,6] = true := by
  decide +kernel

#print axioms four
end BoundaryChecks
