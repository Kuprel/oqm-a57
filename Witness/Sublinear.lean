import Witness.Shorter
import Witness.Sparse

/-!
# Stating the exponent bound for any fixed window width
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset
namespace JointLift
variable {n b l t : ℕ}

open Golay Jordan
variable {d g k w : ℕ}

/-- The complementary construction with the number of inputs estimated
by the sparse expansion instead of the four-bit grouping. -/
theorem multiplier (w : ℕ) (hd : Odd d) (hg : d ≤ 2^g) :
    Has (d*2^(Golay.count w g + 1)) := by
  obtain ⟨m,hm⟩ := hd
  let _ : NeZero d := ⟨by omega⟩
  obtain ⟨J,_,f,hj,hc,hs⟩ := thin (d := d) (a := 1) (m := m) w g (by omega) (by omega)
  obtain ⟨X,_,_,⟨A⟩,hX⟩ := supply J
  let p := Fintype.card J
  apply rise (s := p+1) _ (by unfold p; omega)
  apply normalize (q := d*2^p) (A.matrix f) (A.signs_matrix f m hm hs) (A.ortho_matrix f m hm hc)
  · rw [Fintype.card_prod,ZMod.card,hX]
  · rw [pow_succ]; ring
  · have : 0 < d := by omega
    positivity

/-- An effective sufficient exponent for each choice of w. -/
def sparseLimit (w g : ℕ) := bound g (Golay.count w g + 1)

theorem sparse_orders (w : ℕ) (hd : Odd d) (hg : 50 ≤ Nat.clog 2 d)
    (hk : sparseLimit w (Nat.clog 2 d) ≤ k) : Four (d*2^k) := by
  have hh := multiplier w hd (Nat.le_pow_clog (by decide) d)
  have : 0 < (2:ℕ)^w := by positivity
  exact at_scale (by obtain ⟨m,hm⟩ := hd; omega) hh (by unfold Golay.count; omega)
    (by omega) hk

theorem cost (w g : ℕ) :
    3 * sparseLimit w g ≤ 5*g + 32*(g/(w+2)) + (32*2^w+90) := by
  unfold sparseLimit bound extra Golay.count
  omega

theorem tradeoff {ε : ℝ} (he : 0 < ε) (hw : 64 ≤ 3*ε*((w:ℝ)+2))
    (hg : 2*(32*(2:ℝ)^w+90) ≤ 3*ε*g) :
    (sparseLimit w g:ℝ) ≤ (5/3+ε)*g := by
  let c := g/(w+2)
  have hc : (c:ℝ)*((w:ℝ)+2) ≤ g := by exact_mod_cast Nat.div_mul_le_self g (w+2)
  have ha : 64*(c:ℝ) ≤ 3*ε*g := by
    calc
      _ ≤ 3*ε*((w:ℝ)+2)*c := mul_le_mul_of_nonneg_right hw (by positivity)
      _ = 3*ε*((c:ℝ)*(w+2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)
  have hb : 3*(sparseLimit w g:ℝ) ≤ 5*g + 32*c + (32*2^w+90) := by
    exact_mod_cast cost w g
  linarith

theorem asymptotic (ε : ℝ) (he : 0 < ε) :
    ∃ G : ℕ, ∀ d k : ℕ, Odd d → G ≤ Nat.clog 2 d →
      (5/3+ε)*(Nat.clog 2 d:ℝ) ≤ k → Four (d*2^k) := by
  obtain ⟨w,hw⟩ := exists_nat_gt (64/(3*ε))
  obtain ⟨u,hu⟩ := exists_nat_gt (2*(32*(2:ℝ)^w+90)/(3*ε))
  refine ⟨max 50 u,?_⟩
  intro d k hd hg hk
  have hs : 0 < 3*ε := by positivity
  have hc : (u:ℝ) ≤ Nat.clog 2 d := by exact_mod_cast (show u ≤ Nat.clog 2 d by omega)
  have ha : 64 ≤ 3*ε*((w:ℝ)+2) := by linarith [(div_lt_iff₀ hs).mp hw]
  have hb : 2*(32*(2:ℝ)^w+90) ≤ 3*ε*Nat.clog 2 d := by
    linarith [(div_lt_iff₀ hs).mp hu,mul_le_mul_of_nonneg_left hc hs.le]
  apply sparse_orders w hd (by omega)
  exact_mod_cast (tradeoff he ha hb).trans hk

end JointLift
end A57.Witness
end
