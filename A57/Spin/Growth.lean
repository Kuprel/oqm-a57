import A57.Spin.Family
import A57.Spin.Inputs

/-!
# Unbounded degree and state count at every fixed odd part
-/
set_option autoImplicit false
noncomputable section
namespace A57.Spin
open Finset Matrix
open scoped Classical

open A57.Witness A57.Witness.Word A57.Witness.Double A57.Witness.Many
variable {t g l : ℕ}

variable {d k m s w : ℕ}
open JointLift

theorem multiples [NeZero t] (d : Fin t → ℕ) (hd : ∀ i, Odd (d i))
    (hm : ∀ i, d i ≤ 2^m) (hw : Golay.count w m ≤ s)
    (hg : 100 ≤ g) (ht : 2*t ≤ g) (hs : m+s+1 ≤ g)
    (hl : 40+2*t ≤ l) (hr : 3*markers l+2 ≤ 40*g) :
    Achieved ((∏ i, d i) * 2^(t*(s+1)+40*g+markers l+l+2)) (2^(l+1)) := by
  obtain ⟨A,hA⟩ := scaled_grid d hd hm hw hg ht hs
  have hh := A.grows hl hr
  rw [hA,mul_assoc,← pow_add] at hh
  rwa [show t*(s+1)+40*g+markers l+l+2 = t*(s+1)+(40*g+markers l+l+2) by omega]

def leastBits (l m : ℕ) := max (3*markers l+2) (100+m+Golay.count 0 m)
def sufficient (l m : ℕ) := Golay.count 0 m+1+40*leastBits l m+markers l+l+2

theorem fixed_part (hl : 42 ≤ l) (hd : Odd d) (hm : d ≤ 2^m)
    (hk : sufficient l m ≤ k) : Achieved (d*2^k) (2^(l+1)) := by
  let e := k - sufficient l m
  let g := leastBits l m + e/40
  let s := Golay.count 0 m + e%40
  have h1 : 3*markers l+2 ≤ leastBits l m := le_max_left _ _
  have h2 : 100+m+Golay.count 0 m ≤ leastBits l m := le_max_right _ _
  have hg : 100 ≤ g := by unfold g; omega
  have hs : m+s+1 ≤ g := by unfold g s; omega
  have hr : 3*markers l+2 ≤ 40*g := by unfold g; omega
  have h := multiples (fun _ : Fin 1 => d) (fun _ => hd) (fun _ => hm)
    (show Golay.count 0 m ≤ s by unfold s; omega) hg (by omega) hs hl hr
  have hh : 1*(s+1)+40*g+markers l+l+2 = k := by
    have he : e + sufficient l m = k := Nat.sub_add_cancel hk
    unfold sufficient at he
    unfold s g
    omega
  simpa only [hh,Finset.prod_const,card_univ,Fintype.card_fin,pow_one] using h

theorem arbitrary (hl : 42 ≤ l) (hd : Odd d) :
    ∃ k₀, ∀ k ≥ k₀, Achieved (d*2^k) (2^(l+1)) :=
  ⟨sufficient l (Nat.clog 2 d),fun _ => fixed_part hl hd (Nat.le_pow_clog (by decide) _)⟩

theorem unlimited (b : ℕ) :
    ∃ n s, b ≤ s ∧ Achieved n s := by
  let r := 42 + b
  obtain ⟨k,hk⟩ := arbitrary (l := r) (by unfold r; omega) (by decide : Odd 1)
  exact ⟨_,_,(show b ≤ r+1 by unfold r; omega).trans
    (Nat.lt_pow_self (by decide : 1 < (2:ℕ))).le,hk k le_rfl⟩

end A57.Spin
end
