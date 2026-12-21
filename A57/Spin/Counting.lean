import A57.Spin.Growth
import A57.Spin.PrimeLists

/-!
# Many successful orders with a common state count
-/
set_option autoImplicit false
noncomputable section
namespace A57.Spin
open Finset Matrix
open scoped Classical

namespace Counting
open A57.Witness A57.Witness.JointLift
variable {t l u n : ℕ}

def size (t : ℕ) := (t+40)*(t+7)+1
def bits (t : ℕ) := (t+1)*t
def initial (t l : ℕ) :=
  100 + 2*(t+2)*(t+1) + 4*2^t+7 + 3*markers l+2 + l

theorem sparse (hu : initial t l ≤ u) :
    Golay.count t ((t+2)*u)+1 ≤ 5*u := by
  unfold Golay.count
  rw [Nat.mul_div_cancel_left _ (by omega : 0 < t+2)]
  unfold initial at hu
  omega

theorem popular [NeZero t] (hl : 40+2*t ≤ l) (hu : initial t l ≤ u) :
    Sample (size t*u) (bits t*u) (2^(l+1)) := by
  let m := (t+2)*u
  let s := Golay.count t m
  let g := m+s+1
  let f := t*(s+1)+40*g+markers l+l+2
  have hs : s+1 ≤ 5*u := sparse hu
  unfold initial at hu
  have h1 : 2*(t+2)*(t+1) ≤ u := by omega
  have h2 : u ≤ m := by unfold m; nlinarith
  have h3 : m+5*u = (t+7)*u := by unfold m; ring
  have h4 : 2*t ≤ u := by nlinarith
  have hg : g ≤ (t+7)*u := by unfold g; omega
  have he : bits t*u = (m-u)*t := by
    have h : m-u = (t+1)*u := by
      rw [Nat.sub_eq_iff_eq_add h2]
      unfold m
      ring
    rw [h,bits]
    ring
  rw [he]
  refine via_primes (f := f) (by omega) (by omega) h2 ?_ ?_ ?_
  · exact le_trans (le_of_eq (show 2*m*(t+1) = 2*(t+2)*(t+1)*u by unfold m; ring))
      (Nat.mul_le_mul_right _ h1)
  · calc
      t*m+f = (t+40)*g+markers l+l+2 := by unfold f g; ring
      _ ≤ (t+40)*((t+7)*u)+u := by
        have := Nat.mul_le_mul_left (t+40) hg
        omega
      _ = size t*u := by unfold size; ring
  · intro d hd hm
    exact multiples d hd hm (show Golay.count t m ≤ s from le_rfl)
      (by unfold g; omega) (by unfold g; omega) (le_refl g) hl (by unfold g; omega)

end Counting

end A57.Spin
end
