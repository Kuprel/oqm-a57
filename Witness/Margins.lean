import Witness.Totals

/-!
# The exceptional block exceeds all the ordinary radicands
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset JointLift
namespace Many
variable {r u g m n b t : ℕ}

variable {K : Type} [Fintype K] [DecidableEq K]

namespace Route
variable {G : Grid K} (R : Route G r b)

namespace Book
variable {R} (D : R.Book n)

omit [Fintype K] in
lemma safe_range {h p s z a : ℤ} (hp : 0 ≤ p) (hh : 1 ≤ h)
    (hs : 32*|s| ≤ p) (ha : 8*a ≤ p) (hz : |4*z| ≤ h*(2*a + |2*s|)) :
    18*|s-z| < 4*h*p + 15 := by
  rw [abs_mul,abs_mul,show |(4:ℤ)| = 4 by decide,show |(2:ℤ)| = 2 by decide] at hz
  have hu := mul_le_mul_of_nonneg_left hs (show 0 ≤ h by omega)
  have hv := mul_le_mul_of_nonneg_left ha (show 0 ≤ h by omega)
  have hw := mul_le_mul_of_nonneg_right hh (abs_nonneg s)
  nlinarith [abs_sub s z,mul_nonneg (show 0 ≤ h by omega) hp]

omit [Fintype K] in
theorem margin (hb : 1 ≤ b) (hm : 12 ≤ n+span b)
    {s : ℤ} (hs : |s| < 2^((n+span b)/2+1)) :
    32*|s| ≤ 2^(n+span b) ∧
      (8:ℤ)*(2^n * (4*2^b)) ≤ 2^(n+span b) := by
  constructor
  · calc
      _ ≤ 2^5 * (2:ℤ)^((n+span b)/2+1) := by norm_num; omega
      _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ (by decide) (by omega)
  · calc
      (8:ℤ)*(2^n*(4*2^b)) = 2^(5+n+b) := by rw [pow_add,pow_add]; ring
      _ ≤ (2:ℤ)^(n+span b) := pow_le_pow_right₀ (by decide) (by unfold span; omega)

variable [Nonempty K]

theorem bounded (hb : 1 ≤ b) (hm : 12 ≤ n+span b) (d : G.Label)
    {f : Word (n+span b) → ℤ} (h : Fiber n (b+2) f) (u : Word (n+span b))
    {s : ℤ} (hs : |s| < 2^((n+span b)/2+1)) (i : G.Label) :
    18*|D.modified d f u s i| < ((G.volume univ:ℤ)/4)*2^(n+span b+4)+15 := by
  obtain ⟨hu,hv⟩ := margin hb hm hs
  have he : ((G.volume univ:ℤ)/4)*2^(n+span b+4) = 4*G.volume univ*2^(n+span b) := by
    rw [pow_add]
    have h₀ : 4*((G.volume univ:ℤ)/4) = G.volume univ := by have := G.divides univ_nonempty; omega
    conv => rhs; rw [← h₀]
    ring
  rw [modified,he]
  apply safe_range (a := ∑ j, ∑ c, |D.sample f u j c|) (by positivity)
    (by exact_mod_cast G.volume_pos univ) hu ((mul_le_mul_of_nonneg_left (D.amount h u)
    (by decide : (0:ℤ) ≤ 8)).trans hv)
  rw [R.four_tax]
  exact R.total_abs _ _ _ _

end Book

end Route

end Many
end A57.Witness
end
