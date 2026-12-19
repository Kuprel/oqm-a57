import A57.FourKey

/- A direct execution check. No proof uses the output. -/
set_option autoImplicit false
namespace FourSteps
open Matrix A57.Search A57.Compute

abbrev V := Fin 4
def D := ticks 4 1

def mark (a : ℕ) : Digit D := ⟨a % (D+1), Nat.mod_lt _ (Nat.succ_pos _)⟩

def energyDigit (a : ℕ) : Fin (2*4^3*D+1) :=
  ⟨(a*D) % (2*4^3*D+1), Nat.mod_lt _ (Nat.succ_pos _)⟩

def seed : Param V 1 :=
  (![mark (D/4), mark (D/4), mark (D/2), mark 0],
   ![mark (D/4), mark (D/4), mark 0, mark (D/2)],
   ![mark 0, mark 0, mark D, mark D],
   ![energyDigit 66, energyDigit 62, energyDigit 88, energyDigit 64])

def signs : Signs V :=
  ![![true,true,true,true], ![true,true,false,false],
    ![true,false,true,true], ![true,true,true,false]]

def key := A57.FourFrame.key
def slots : Slots V := ![(0,0),(2,2),(0,1),(0,2)]
def cycle := A57.FourFrame.cycle
def matching := A57.FourFrame.matching

end FourSteps

open FourSteps A57.Compute

def main : IO Unit := do
  unless (listAll (Fin 0) 245760).card == 0 && (listAll (Fin 1) 245760).card == 0 do
    throw <| IO.userError "A listing should be empty below order two"
  IO.println "Full listings at orders zero and one are empty."
  unless weight seed 0 == 0 && decide (GoodQ seed 0 4 signs) &&
      decide (readKey seed 0 signs = key) do
    throw <| IO.userError "Failed sign or rounding check"
  IO.println "One parameter recovers the shifted four-cycle key at band zero."
  let L := leaves seed 0
  unless decide (key ∈ L) do
    throw <| IO.userError "All-sign branch search lost the key"
  IO.println s!"The full sign search for this parameter retains {L.card} leaves including the key."
  unless decide (Ready key slots) && !decide (Ready cycle slots) &&
      !decide (Ready key (fun _ => (0,0))) do
    throw <| IO.userError "Failed minor or loop test"
  IO.println "The shifted key passes. The unshifted key and a singular chart fail."
  let B := ball key slots
  let P := pieces B
  let S := grow P 4
  let A := S.filter (Pass key)
  unless B.card == 9 && decide (P = {cycle,matching}) &&
      decide (S = {0,cycle,matching,cycle+matching}) && decide (A = {cycle}) do
    throw <| IO.userError s!"Unexpected extraction. Sizes {B.card}, {P.card}, {S.card}, {A.card}"
  IO.println "The ball has 9 elements, 2 oriented pieces and 4 sums. Only the four-cycle survives."
