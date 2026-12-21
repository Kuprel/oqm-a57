import Witness.OddFactors

/-!
# A finite lower bound on the number of distinct orders
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset JointLift
namespace Many
variable {r u g m n b t : ℕ}

def budget (r : ℕ) := (6*r+11)*(32*r+2)
def yieldBits (r : ℕ) := (32*r-1)*(4*r)
def start (r : ℕ) := max (64*r*(4*r+1)) (8*2^(256*r) + 14)

theorem sparse_size (hr : 12 ≤ r) (hu : start r ≤ u) :
    Golay.count (256*r) (32*r*u)+1 ≤ u := by
  let z := (32*r*u)/(256*r+2)
  have hz : 8*z ≤ u := by
    apply le_of_mul_le_mul_left _ (by omega : 0 < 32*r)
    have h : z*(256*r+2) ≤ 32*r*u := Nat.div_mul_le_self _ _
    nlinarith
  have ht : 8*2^(256*r) + 14 ≤ u := (le_max_right _ _).trans hu
  unfold Golay.count
  unfold z at hz
  omega

theorem distinct (hr : 12 ≤ r) (hu : start r ≤ u) :
    Count (budget r*u+6) (yieldBits r*u) := by
  have hm : 64*r*(4*r+1) ≤ u := (le_max_left _ _).trans hu
  have ha : 10*r ≤ u := by nlinarith
  have hb : u ≤ 32*r*u := by nlinarith
  have ht := many_factors hr ha le_rfl (sparse_size hr hu)
  have hl : 2*(32*r*u)*(Fintype.card (Axis r)+1) ≤ u*u := by
    rw [Axis.size]
    apply le_trans _ (Nat.mul_le_mul_right u hm)
    exact le_of_eq (by ring)
  have h := accumulate ht (by omega) (by omega) hb hl
  rw [Axis.size] at h
  have h₁ : (6*r+11)*(32*r*u+2*u)+6 = budget r*u+6 := by unfold budget; ring
  have h₂ : (32*r*u-u)*(4*r) = yieldBits r*u := by
    unfold yieldBits
    rw [mul_right_comm (32*r-1),Nat.sub_mul (32*r) 1,one_mul]
  rwa [h₁,h₂] at h

theorem room (r : ℕ) : 0 < budget r := by unfold budget; positivity

end Many
end A57.Witness
end
