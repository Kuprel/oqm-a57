import A57.Spin.Slots

/-!
# Nonzero responses away from the joint constant column
-/
set_option autoImplicit false
noncomputable section
namespace A57.Spin
open Finset Matrix
open scoped Classical

open A57.Witness A57.Witness.Word A57.Witness.Double A57.Witness.Many
variable {t g l : ℕ}

namespace ArrayData
variable (A : ArrayData t g)

variable (B : A.Table)

def sumAt (q : Space g) (x : A.G.Label) :=
  Probe.detector (A.probes B) q + A.total (A.assignment B) q x

theorem sum_zero : A.sumAt B (zero _) A.G.unit = 0 := by
  rw [sumAt,Probe.low_zero,A.total_zero,add_zero]

theorem sum_div (q : Space g) (x : A.G.Label) : (2:ℤ)^g ∣ A.sumAt B q x := by
  apply dvd_add (Probe.low_div _ _)
  apply dvd_sum
  exact fun j _ => dvd_trans (pow_dvd_pow _ (show g ≤ 3*g by omega)) (A.low_scale _ _ _ j)

theorem small_sum {q : Space g} {x : A.G.Label} (hn : ¬(q = zero _ ∧ x = A.G.unit)) :
    ∃ a < 4*g, ord a (A.sumAt B q x) := by
  by_cases h : q = zero _
  · subst q
    rw [sumAt,Probe.low_zero,zero_add]
    exact A.total_ord (A.assignment B) (fun he => hn ⟨rfl,he⟩)
  obtain ⟨a,ha,he⟩ := Probe.detects (A.probes B) h
  have := A.big
  exact ⟨a,by omega,he.add_high (dvd_sum fun j _ =>
    dvd_trans (pow_dvd_pow _ (show a+1 ≤ 3*g by omega)) (A.low_scale _ _ _ j))⟩

def massAt (x : A.G.Label) : ℤ := if x = A.G.unit then A.G.volume univ else 0

/-- All channels share the transform of this sign function. -/
def common (v : Space g → ℤ) (c : Bool) (q : Space g) (x : A.G.Label) : ℤ :=
  (if c then -4 + 2*A.massAt x*fourier v q else 0) - 2*A.sumAt B q x

def readout (v : Space g → ℤ) (c : Bool) (q : Space g) (x : A.G.Label) (i : Control t) : ℤ :=
  A.common B v c q x - 2*A.correction B q x i

theorem common_zero (v : Space g → ℤ) :
    A.common B v false (zero _) A.G.unit = 0 := by simp [common,A.sum_zero]

theorem balanced (v : Space g → ℤ) (i : Control t) :
    A.readout B v false (zero _) A.G.unit i = 0 := by
  rw [readout,A.common_zero,A.correction_zero]; norm_num

theorem flag_off (v : Space g → ℤ) (q : Space g) (x : A.G.Label) :
    (2:ℤ)^3 ∣ A.common B v false q x := by
  have h := dvd_trans (pow_dvd_pow _ (show 3 ≤ g by have := A.big; omega)) (A.sum_div B q x)
  simp only [common,Bool.false_eq_true,if_false,zero_sub,dvd_neg]
  exact dvd_mul_of_dvd_right h _

variable [NeZero t]

theorem mass_div (x : A.G.Label) : (4:ℤ) ∣ A.massAt x := by
  unfold massAt
  split
  · exact_mod_cast (dvd_trans (by decide : 4 ∣ 256) (A.G.divides univ_nonempty))
  · exact dvd_zero _

theorem flag_on (v : Space g → ℤ) (q : Space g) (x : A.G.Label) :
    ord 2 (A.common B v true q x) := by
  have hx := A.mass_div x
  have hq : (4:ℤ) ∣ A.sumAt B q x :=
    dvd_trans (pow_dvd_pow _ (show 2 ≤ g by have := A.big; omega)) (A.sum_div B q x)
  simp only [common,if_true]
  rw [add_sub_assoc]
  apply (show ord 2 (-4) from ⟨-1,rfl,rfl⟩).add_high
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hq
  exact ⟨a*fourier v q-b,by rw [ha,hb]; ring⟩

theorem distinguish_flag (v : Space g → ℤ) (c : Bool) (q : Space g) (x : A.G.Label) :
    (2:ℤ)^3 ∣ |A.common B v c q x| ↔ c=false := by
  rw [dvd_abs]
  cases c
  · exact iff_of_true (A.flag_off _ _ _ _) rfl
  · exact iff_of_false (fun h => by have := (A.flag_on B v q x).bound h; omega) (by decide)

theorem limit (v : Space g → ℤ) (c : Bool) (q : Space g) (x : A.G.Label)
    (hn : ¬(c=false ∧ q=zero _ ∧ x=A.G.unit)) : ¬(2:ℤ)^(5*g) ∣ A.common B v c q x := by
  intro hd
  have := A.big
  cases c
  · obtain ⟨a,ha,he⟩ := A.small_sum B (q := q) (x := x) (fun e => hn ⟨rfl,e⟩)
    have hh := he.twice.neg.bound (show (2:ℤ)^(5*g) ∣ -(2*A.sumAt B q x) by
      simpa only [common,Bool.false_eq_true,if_false,zero_sub] using hd)
    omega
  · have := (A.flag_on B v q x).bound hd
    omega

theorem present (v : Space g → ℤ) (c : Bool) (q : Space g) (x : A.G.Label)
    (hn : ¬(c=false ∧ q=zero _ ∧ x=A.G.unit)) (i : Control t) :
    A.readout B v c q x i ≠ 0 := by
  intro hz
  apply A.limit B v c q x hn
  rw [sub_eq_zero.mp hz]
  exact dvd_mul_of_dvd_right (A.correction_dvd _ _ _ _) _

end ArrayData

end A57.Spin
end
