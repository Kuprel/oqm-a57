import A57.Hankel.Search

/-!
# Direct evaluation of the rational count

The four-cycle has adjacent marks. The negative checks distinguish a
missing pivot, a wrong moment and a full-rank average. No input graph
matrix or external certificate is used by these calls.
-/
set_option autoImplicit false
open A57.Hankel A57.Boundary

def encode (n : ℕ) (f : ℕ → Port → Port → ℕ) : Word (Fin n) :=
  fun k i j =>
    let bound := Fintype.card (Fin n) ^ (k.val+2)
    ⟨min (f k.val i j) bound,Nat.lt_succ_of_le (min_le_right _ _)⟩

def square (k : ℕ) (i j : Port) : ℕ :=
  match i,j with
  | none,none => 4 * 2^k
  | some _,none | none,some _ => 2^k
  | some b,some c =>
    if k = 0 then if b = c then 1 else 0
    else if decide (b = c) == decide (k%2 = 0) then 2^(k-1) else 0

def triangle (k : ℕ) (i j : Port) : ℕ :=
  match i,j with
  | none,none => 3 * 2^k
  | some _,none | none,some _ => 2^k
  | some b,some c =>
    let d := if k%2 = 0 then (2^k+2)/3 else (2^k-2)/3
    if b = c then d else (2^k-d)/2

def wrong (k : ℕ) (i j : Port) : ℕ :=
  if k = 7 ∧ i = none ∧ j = none then 513 else square k i j

def check (name : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError (name ++ " failed"))
  IO.println (name ++ " passed")

def main : IO Unit := do
  let w := encode 4 square
  let e := A57.Hankel.index 4
  check "Four-cycle, first nonsingular split is 2+2" (choose e w == some 2)
  let S := cached (space w (layout e 2))
  let pool := S.pool (layout e 2)
  check "Four-cycle, four vectors in one residue"
    (pool.card == 4 && (pool.image residue).card == 1)
  check "Four-cycle, one marked class" (evaluate w == 1)
  check "Altered seventh moment, zero classes" (evaluate (encode 4 wrong) == 0)
  let zero := encode 4 (fun _ _ _ => 0)
  check "Zero word, no nonsingular split" (choose e zero == none && evaluate zero == 0)
  let t := encode 3 triangle
  check "Triangle, nonsingular split but zero classes"
    ((choose (A57.Hankel.index 3) t).isSome && evaluate t == 0)
  check "Empty order, zero marked classes" (total 0 == 0)
