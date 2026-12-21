import Witness.DenseOrders

/-!
# Two unconditional order bounds
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset
namespace JointLift
variable {n b l t : ℕ}

variable {d g s k : ℕ}

def start (g : ℕ) := max (g+3) (50-g)

def limit (g : ℕ) := min (7*g+17) (bound g (start g))

theorem improved (hd : Odd d) (hk : limit (Nat.clog 2 d) ≤ k) : Four (d*2^k) := by
  by_cases h : 7*Nat.clog 2 d + 17 ≤ k
  · exact all_orders d k hd h
  have hk' : bound (Nat.clog 2 d) (start (Nat.clog 2 d)) ≤ k := by
    unfold limit at hk
    omega
  have hg : 2 ≤ Nat.clog 2 d := by
    unfold bound start extra at hk'
    omega
  obtain ⟨s,_,hs,hh⟩ := scale_exists hd hg (Nat.le_pow_clog (by decide) d)
  have hr : Has (d*2^(start (Nat.clog 2 d))) := rise hh (hs.2.trans (le_max_left _ _))
  exact at_scale (by obtain ⟨a,h⟩ := hd; omega) hr (by unfold start; omega)
    (by unfold start; omega) hk'

theorem formula (g : ℕ) :
    limit g = if g ≤ 15 then 7*g+17 else
      if g ≤ 23 then 144-g else 3*g+18+2*((2*g+2)/3) := by
  unfold limit bound extra start
  split_ifs <;> omega

end JointLift
end A57.Witness
end
