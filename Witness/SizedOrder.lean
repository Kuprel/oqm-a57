import Witness.Spacing

/-!
# A graph on four lists of independent odd factors
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset JointLift
namespace Many
variable {r u g m n b t : ℕ}

namespace Sized
variable {G : Grid (Axis r)} (H : Sized G g u)

include H

theorem order (hr : 12 ≤ r) (hg : 32*r*u ≤ g) :
    Four (G.volume univ * 2^((2*r+11)*(g+2*u)+6)) := by
  have hu := H.enough
  have hp := H.pos
  have hg' : 2*u+4 ≤ g := by nlinarith
  let b := g+2*u
  let m := (2*r+11)*b
  let L := H.paths hr hg'
  have hb : 2*r+4 ≤ b := by unfold b; omega
  have ht : (2*r+8+3)*b ≤ m := le_rfl
  have hm : span b + 4 ≤ m := by unfold span m; nlinarith
  have hlow : m/2+4 ≤ (r+8)*g := by
    unfold m b
    have ht' : (2*r+11)*(g+2*u)+8 ≤ 2*((r+8)*g) := by nlinarith
    omega
  have hsmall (s : Bool) : Fintype.card (H.branch hr s).Tickets < 2^(m - span b) := by
    apply (H.branch hr s).tickets H.upper _ (by unfold b at hb; omega) ht
    change (Axis.root hr).card + r ≤ 2*r+8
    rw [Axis.length]
    omega
  have hbig : Fintype.card H.E.Tickets < 2^(m - span b) := by
    apply H.E.tickets H.upper _ hb ht
    simp [E]
  have hv : 2^(m/2+4) ≤ G.volume (Axis.root hr) := by
    apply le_trans _ (G.lower H.lower (Axis.root hr))
    rw [Axis.length]
    exact Nat.pow_le_pow_right (by decide) hlow
  let _ : Nonempty (Axis r) := ⟨Axis.main r ⟨0,by omega⟩⟩
  apply L.layout (by unfold b at hb; omega) hm hbig (hsmall false) (hsmall true) hv

theorem top : G.volume univ * 2^((2*r+11)*(g+2*u)+6) ≤ 2^((6*r+11)*(g+2*u)+6) := by
  have hh := G.upper H.upper univ
  rw [card_univ,Axis.size] at hh
  apply le_trans (Nat.mul_le_mul_right _ hh)
  rw [← pow_add]
  exact le_of_eq (by congr 1; ring)

end Sized

end Many
end A57.Witness
end
