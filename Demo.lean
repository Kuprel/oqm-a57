import math.MixingRecipe

/- Run this example with `lake env lean --run Demo.lean`. It is a separate
execution check. The correctness proofs do not depend on its output. -/

open SpectralMixing.Layers.Exact

namespace Example
abbrev V := Fin 4

def raw : V → Matrix V V ℤ :=
  ![!![1,0,0,0; 0,1,0,0; 0,0,0,1; 0,0,1,0],
    !![0,0,0,0; 0,0,0,0; 0,0,1,-1; 0,0,-1,1],
    !![0,1,0,0; 1,0,0,0; 0,0,0,1; 0,0,1,0],
    !![0,0,1,1; 0,0,1,1; 1,1,0,0; 1,1,0,0]]

def exampleTable : Recipe V where
  data i u v :=
    match raw i u v with
    | 0 => some ⟨0, by decide⟩
    | 1 => some ⟨1, by decide⟩
    | _ => none
  a := 0
  b := 2
  cell := ![(0,0), (2,2), (0,1), (0,2)]
  pick := {(0,0,2), (0,0,3), (0,2,3), (2,0,1), (2,0,3)}

def word (x y : Bool) : exampleTable.Bits :=
  fun e => if e.val = (0,1) then x else y

end Example

open Example

def main : IO Unit := do
  unless (SpectralMixing.Layers.Exact.enumerate (Fin 0)).card == 0 do
    throw <| IO.userError "nonempty order zero"
  unless (SpectralMixing.Layers.Exact.enumerate (Fin 1)).card == 0 do
    throw <| IO.userError "nonempty order one"
  IO.println "The entire enumerations at orders 0 and 1 are empty."
  let E := exampleTable
  -- Empty or dependent basis, coincident loop labels, repeated or misplaced cells,
  -- zero data and an asymmetric layer.
  let invalid := [
    {E with pick := ∅},
    {E with pick := insert (0, 0, 0) E.pick},
    {E with a := 1, b := 0},
    {E with cell := ![(0,0),(2,2),(0,1),(0,1)]},
    {E with cell := ![(0,0),(2,2),(0,1),(1,3)]},
    {E with data := fun _ _ _ => some ⟨0,by decide⟩},
    {E with data := fun i u v => if (i,u,v) = (0,0,3) then none else E.data i u v} ]
  for D in invalid do
    if D.Ready then throw <| IO.userError "Accepted an invalid table"
  IO.println "Rejected all seven altered inputs."
  let expected : Matrix V V ℚ := !![0,0,1,1; 0,0,1,1; 1,1,0,0; 1,1,0,0]
  let run := exampleTable.run
  for x in [false,true] do
    for y in [false,true] do
      let result := run (word x y)
      let bits := s!"{x.toNat}{y.toNat}"
      let target := if (!x && y) then some expected else none
      unless result = target do throw <| IO.userError s!"Unexpected matrix for {bits}"
      IO.println s!"{bits} {if result.isSome then "accepted, exact four-cycle matrix" else "rejected"}"
  IO.println "The rational calculation agrees on all four words."
