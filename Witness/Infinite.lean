import Witness.Unused
import Witness.Assembly
import Mathlib.Data.Nat.Log

/-!
# The resulting orders

For every fixed odd part the four-state conclusion holds at all
sufficiently large exponents. The required Hadamard matrix is built
from disjoint complementary sequences in the preceding modules.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset Tiles
open scoped Classical
variable {d h g s b t L : ℕ}

theorem Has.apply (hh : Has h) (size : h ≤ 2^b) (hL : 1 ≤ L)
    (scale : 512 ∣ h*2^L) (wide : 16 ≤ width L b) (ht : b ≤ t) :
    Four (h * 2^(width L b+t+2)) := by
  obtain ⟨I,_,_,⟨H⟩,rfl⟩ := hh
  have mul : (256:ℤ) ∣ (H.q:ℤ)*2^L := by
    have e : 256 ∣ H.q*2^L := by
      rw [H.size,mul_assoc] at scale
      omega
    exact_mod_cast e
  obtain ⟨B,hsep,hfree⟩ := Short.Start.supply (width L b) t wide
  let U := (univ : Finset (Word t)).erase (zero t)
  have room : Fintype.card I ≤ U.card+1 := by
    rw [show U.card+1 = (univ : Finset (Word t)).card from
      Finset.card_erase_add_one (mem_univ _),card_univ,Word.card]
    exact size.trans (Nat.pow_le_pow_right (by decide) ht)
  obtain ⟨hc,hg⟩ := Base.hadamard H size hL mul B hsep U room (notMem_erase _ _)
    (fun a ha => hfree a (mem_erase.mp ha).1)
  exact ⟨Base.Site (width L b+t) I,inferInstance,inferInstance,hc,hg⟩

/-- Each further bit can be used as an extra address bit. -/
def cutoff (g s : ℕ) : ℕ := 3*g + 4*s + 2*max 1 (9-s) + 3

theorem extend_order (hh : Has (d*2^s)) (hd : d ≤ 2^g)
    (k : ℕ) (hk : cutoff g s ≤ k) :
    Four (d * 2^k) := by
  let b := g+s
  let L := max 1 (9-s)
  let t := k-s-width L b-2
  have size : d*2^s ≤ 2^b := by
    rw [show b = g+s from rfl,pow_add]
    exact Nat.mul_le_mul_right _ hd
  have hL : 1 ≤ L := le_max_left _ _
  have hpow : 9 ≤ s+L := by unfold L; omega
  have scale : 512 ∣ d*2^s * 2^L := by
    rw [mul_assoc,← pow_add]
    exact dvd_mul_of_dvd_right (pow_dvd_pow (2:ℕ) hpow) _
  have hw : 16 ≤ width L b := by unfold width b; omega
  have ht : b ≤ t := by unfold cutoff at hk; unfold t width L b; omega
  have e : s+(width L b+t+2) = k := by unfold cutoff at hk; unfold t width L b; omega
  have h := hh.apply size hL scale hw ht
  rwa [mul_assoc,← pow_add,e] at h

theorem all_powers (k : ℕ) (hk : 17 ≤ k) : Four (2^k) :=
  Short.Start.powers k hk

theorem triple (k : ℕ) (hk : 31 ≤ k) : Four (3*2^k) :=
  extend_order (s := 2) Has.twelve (show 3 ≤ 2^2 by decide) k hk

/-- The smaller of two bounds on the complementary set handles all g. -/
theorem general (hh : Has (d*2^s)) (hd : d ≤ 2^g)
    (bound : s+2 ≤ 2*g ∧ s ≤ g+3) (k : ℕ) (hk : 7*g+17 ≤ k) :
    Four (d*2^k) := by
  apply extend_order hh hd k
  unfold cutoff
  omega

theorem scale_exists (hd : Odd d) (hg : 2 ≤ g) (le : d ≤ 2^g) :
    ∃ s, 1 ≤ s ∧ (s+2 ≤ 2*g ∧ s ≤ g+3) ∧ Has (d*2^s) := by
  obtain ⟨m,hm⟩ := hd
  obtain ⟨a,rfl⟩ : ∃ a, g = a+2 := ⟨g-2,by omega⟩
  rw [pow_succ] at le
  obtain ⟨s,hs,hb,hh⟩ := Jordan.construct d m a hm (by omega)
  exact ⟨s,hs,by omega,hh⟩

def threshold (d : ℕ) : ℕ :=
  7 * Nat.clog 2 d + 17

/-- Theorem H for every odd part, with no matrix or graph hypotheses. -/
theorem all_orders (d k : ℕ) (hd : Odd d) (hk : threshold d ≤ k) :
    Four (d*2^k) := by
  by_cases h : d = 1
  · subst d
    rw [one_mul]
    exact all_powers k (by unfold threshold at hk; omega)
  have hb := Nat.le_pow_clog (b := 2) (by decide) d
  have hg : 2 ≤ Nat.clog 2 d := by
    by_contra! e
    have ht : d ≤ 2^1 := hb.trans (Nat.pow_le_pow_right (by decide) (show Nat.clog 2 d ≤ 1 by omega))
    obtain ⟨m,hm⟩ := hd
    omega
  obtain ⟨s,_,b,hh⟩ := scale_exists hd hg hb
  exact general hh hb b k hk

theorem eventually (d : ℕ) (hd : Odd d) :
    ∃ k₀, ∀ k ≥ k₀, Four (d*2^k) := ⟨threshold d,fun k hk => all_orders d k hd hk⟩

end A57.Witness
end
