import A57.Twelve.Lists

/-!
# Column choices for the direct construction on 4 bits
-/
set_option autoImplicit false
noncomputable section
namespace A57.Twelve
open A57.Witness
open scoped Classical

def direct4L : Code 4 (Fin 12) := fun z =>
  let t : List (Mark (Fin 12)) :=
    [⟨-1,-1,8⟩,⟨-1,-1,7⟩,⟨-1,-1,4⟩,⟨1,1,11⟩,
     ⟨1,1,7⟩,⟨1,1,6⟩,⟨0,1,5⟩,⟨1,1,8⟩,
     ⟨0,-1,7⟩,⟨-1,-1,3⟩,⟨-1,-1,2⟩,⟨-1,-1,8⟩,
     ⟨0,-1,5⟩,⟨0,1,8⟩,⟨-1,-1,7⟩,⟨1,1,9⟩]
  t.getD (Powers.num z) ⟨0,1,0⟩

def direct4M : Code 4 (Fin 12) := fun z =>
  let t : List (Mark (Fin 12)) :=
    [⟨0,-1,9⟩,⟨-1,-1,5⟩,⟨1,1,8⟩,⟨-1,-1,4⟩,
     ⟨0,-1,0⟩,⟨-1,-1,2⟩,⟨-1,-1,0⟩,⟨1,1,11⟩,
     ⟨-1,-1,8⟩,⟨-1,-1,8⟩,⟨0,-1,11⟩,⟨-1,-1,8⟩,
     ⟨-1,-1,4⟩,⟨1,1,10⟩,⟨-1,-1,6⟩,⟨1,1,9⟩]
  t.getD (Powers.num z) ⟨0,1,0⟩

def direct4R : Code 4 (Fin 12) := fun z =>
  let t : List (Mark (Fin 12)) :=
    [⟨0,1,9⟩,⟨-1,-1,8⟩,⟨1,1,7⟩,⟨0,-1,6⟩,
     ⟨1,1,8⟩,⟨-1,-1,9⟩,⟨1,1,4⟩,⟨-1,-1,11⟩,
     ⟨-1,-1,1⟩,⟨0,1,5⟩,⟨-1,-1,0⟩,⟨1,1,4⟩,
     ⟨1,1,0⟩,⟨-1,-1,3⟩,⟨-1,-1,1⟩,⟨1,1,10⟩]
  t.getD (Powers.num z) ⟨0,1,0⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem direct4 : baseTest 6 0 direct4L direct4M direct4R = true := by
  decide +kernel

end A57.Twelve
end
