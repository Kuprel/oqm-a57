import Witness.Axis
import Witness.Room

/-!
# Multipliers of increasing binary lengths
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset JointLift
namespace Many
variable {r u g m n b t : ℕ}

def length (g u j : ℕ) := g+u+5*j

structure Sized (G : Grid (Axis r)) (g u : ℕ) : Prop where
  enough : 10*r ≤ u
  pos : 0 < u
  high : ∀ i, G.h i ≤ 2^(length g u (Axis.depth i))
  low : ∀ i, 2^(length g u (Axis.depth i)-1) ≤ G.h i

namespace Sized
variable {G : Grid (Axis r)} (H : Sized G g u)

include H

theorem lower (i : Axis r) : 2^g ≤ G.h i := by
  refine le_trans (Nat.pow_le_pow_right (by decide) ?_) (H.low i)
  unfold length
  have := H.pos
  omega

theorem upper (i : Axis r) : G.h i ≤ 2^(g+2*u) := by
  refine (H.high i).trans (Nat.pow_le_pow_right (by decide) ?_)
  have := Axis.bound i
  have := H.enough
  unfold length
  omega

theorem gap {j : ℕ} {i : Axis r} (h : j < Axis.depth i) :
    8*2^(length g u j) < G.h i := by
  rw [show (8:ℕ) = 2^3 by decide,← pow_add]
  apply lt_of_lt_of_le _ (H.low i)
  exact Nat.pow_lt_pow_right (by decide) (by unfold length; omega)

def E : Route G (2*r) (g+2*u) where
  root := ∅
  ix := Axis.main r
  fresh := by simp
  bits j := length g u j.val
  cap j := by have := H.enough; unfold length; omega
  enough j := H.high (Axis.main r j)
  spread i j hij := H.gap (i := Axis.main r j) hij

def branch (hr : 12 ≤ r) (s : Bool) : Route G r (g+2*u) where
  root := Axis.root hr
  ix := Axis.channel r s
  fresh := Axis.fresh hr s
  bits j := length g u j.val
  cap j := by have := H.enough; unfold length; omega
  enough j := H.high (Axis.channel r s j)
  spread i j hij := H.gap (i := Axis.channel r s j) hij

theorem branches (hr : 12 ≤ r) (hg : 2*u+4 ≤ g) (s : Bool) :
    (H.branch hr s).Reserve := by
  apply Route.reserve _ H.lower _ (by omega)
  change (Axis.root hr).card + r + 2 ≤ Fintype.card (Axis r)
  rw [Axis.length,Axis.size]
  omega

def paths (hr : 12 ≤ r) (hg : 2*u+4 ≤ g) : Paths G r (g+2*u) where
  E := H.E
  S := H.branch hr false
  T := H.branch hr true
  empty := rfl
  common := rfl
  nonempty := card_pos.mp (by change 0 < (Axis.root hr).card; rw [Axis.length]; omega)
  shared := Axis.early hr
  cover := Axis.covered
  first := H.E.reserve H.lower (by
    change (∅ : Finset (Axis r)).card + 2*r + 2 ≤ Fintype.card (Axis r)
    rw [card_empty,Axis.size]
    omega) (by omega)
  second := H.branches hr hg false
  third := H.branches hr hg true

end Sized

end Many
end A57.Witness
end
