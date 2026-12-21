import A57.Spin.Matches

/-!
# The binary graph from the label matrices
-/
set_option autoImplicit false
noncomputable section
namespace A57.Spin
open Finset Matrix
open scoped Classical

open A57.Witness A57.Witness.Word A57.Witness.Double
variable {l n m : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z]

namespace Carrier
variable (R : Carrier Z l)

variable (P : Paired l)

def links (v : Side l) (i : Dir l) (b : Bool) (x y : Label Z l) :=
  R.joinAt P i (v.2 ^^ b) (signAt v.1 v.2 b i) (add x.1 y.1) x.2 y.2

theorem reverse_link (v : Side l) (i : Dir l) (b : Bool) (x y : Label Z l) :
    R.links P v i b x y = R.links P (hop v.1 i,b) i v.2 y x := by
  simp only [links,sign_symm,Word.comm y.1 x.1]
  rw [Bool.xor_comm b v.2]
  simp only [joinAt,R.symmetric i y.2 x.2]

def layout : Layout (Label Z l) l where
  axes := R.axes
  basis := R.basis.walsh (markers l)
  inside x y := R.inside (add x.1 y.1) x.2 y.2
  cross := R.links P
  symmetric x y := by rw [Word.comm,R.inside_swap]
  zero x := by rw [Word.self,R.inside_zero]
  binary x y := R.inside_binary _ _ _
  partner := R.reverse_link P
  bit v i b x y := R.join_binary P _ _ _ (sign_abs _ _ _ _) _ _ _
  offset x := R.offset x.1 x.2
  panel := R.panel P
  equation := R.inside_acts
  matching x u v i b := R.match_action P v i b x u
  separate := R.separate P
  trivial := by
    refine ⟨(zero _,R.base),R.light P false (zero _),?_⟩
    simp [panel]
    rfl
  active := by
    obtain ⟨u,hu⟩ := R.other
    refine ⟨(zero _,u),orientation (l := l) (zero _),R.dark P (zero _) u,?_,R.dark_ne _ _ hu⟩
    simp only [panel,if_neg hu]
    rfl

theorem unit_column : (R.layout P).constant := by
  refine ⟨(zero _,R.base),R.light P false (zero _),?_,?_⟩
  · simp [layout,panel]
    rfl
  · intro x y
    simp only [layout,Flat.walsh,of_apply,at_zero,R.ones x.2 y.2]

include R in
theorem gives :
    Achieved ((2:ℕ)^markers l * Fintype.card Z * 2^(l+1)) (2^(l+1)) := by
  simpa only [Label,Marker,Fintype.card_prod,Word.card] using
    (R.layout (pattern l)).actual (R.unit_column (pattern l))

end Carrier

end A57.Spin
end
