import A57.Spin.Strip

/-!
# Values on the constant and selected columns
-/
set_option autoImplicit false
noncomputable section
namespace A57.Spin
open Finset Matrix
open scoped Classical

open A57.Witness A57.Witness.Word A57.Witness.Double
variable {g : ℕ} {K : Type} [Fintype K] [DecidableEq K]

namespace Strip
variable (S : Strip K g) (D : Output S.request)

def tap (k : K) (f : K → ℤ) := (if S.center = k then ∑ j, f j else 0) - f k

def baseline (q : Space g) (k : K) := S.tap k (S.low D q)
def signal (q : Space g) (k : K) := S.tap k (S.high D q)

theorem tap_sum (k : K) (f : K → ℤ) :
    (∑ j, f j * ((if S.center = k then 1 else 0) - (if j = k then 1 else 0))) = S.tap k f := by
  rw [tap]
  simp [mul_sub,sum_sub_distrib,mul_ite]

theorem tap_dvd {a : ℕ} (k : K) (f : K → ℤ) (hf : ∀ j, (2:ℤ)^a ∣ f j) :
    (2:ℤ)^a ∣ S.tap k f := by
  apply dvd_sub _ (hf k)
  split
  · exact dvd_sum fun j _ => hf j
  · exact dvd_zero _

theorem small_dvd (q : Space g) (k : K) : (2:ℤ)^S.shift ∣ S.baseline D q k := by
  apply S.tap_dvd
  intro j
  by_cases h : S.writeAt j none = true
  · exact (ord.pure ((S.size D q j none).trans (if_pos h))).dvd
  rw [low,(S.zero_iff _ _ _ _).mpr (Bool.eq_false_iff.mpr h)]
  exact dvd_zero _

theorem low_unit (k : K) : |S.baseline D (zero _) k| = if S.used k then 2^S.shift else 0 := by
  rw [baseline,tap,S.low_total,ite_self,zero_sub,abs_neg,low,S.size]
  rfl

theorem small_zero (k : K) :
    S.baseline D (zero _) k = 0 ↔ S.key k = S.key S.center := by
  rw [← abs_eq_zero,S.low_unit,used]
  by_cases h : S.key k = S.key S.center <;> simp [h]

theorem small_value (k : K) (h : S.baseline D (zero _) k ≠ 0) :
    ord S.shift (S.baseline D (zero _) k) := by
  apply ord.pure
  rw [S.low_unit]
  split
  · rfl
  · rename_i he
    simp [used] at he
    exact (h ((S.small_zero _ _).mpr he)).elim

omit [Fintype K] [DecidableEq K] in
theorem binary_digit (q : Space g) (k : K) (j : Fin (g+1)) :
    D.v (k,some j) q = 0 ∨ |D.v (k,some j) q| = 2^(5*g+2*j.val) := by
  rw [S.zero_iff,S.size]
  cases h : S.writeAt k (some j) <;> simp [cost]

omit [Fintype K] [DecidableEq K] in
theorem high_dvd (q : Space g) (k : K) : (2:ℤ)^(5*g) ∣ S.high D q k := by
  apply dvd_sum
  intro j _
  rcases S.binary_digit D q k j with h|h
  · rw [h]; exact dvd_zero _
  exact dvd_trans (pow_dvd_pow _ (Nat.le_add_right _ _)) (ord.pure h).dvd

theorem signal_dvd (q : Space g) (k : K) : (2:ℤ)^(5*g) ∣ S.signal D q k :=
  S.tap_dvd _ _ (S.high_dvd D q)

omit [Fintype K] [DecidableEq K] in
theorem spread (q : Space g) (k : K) (j : Fin (g+1)) :
    (2:ℤ)^(5*g+1) ∣ D.v (k,some j) q - D.v (k,some j) (zero _) := by
  have he : |D.v (k,some j) q| = |D.v (k,some j) (zero _)| := by
    rw [S.size,S.size]
  rcases abs_eq_abs.mp he with h|h
  · rw [h,sub_self]; exact dvd_zero _
  · rw [h,show -D.v (k,some j) (zero _) - D.v (k,some j) (zero _) =
        -(2*D.v (k,some j) (zero _)) by ring,dvd_neg,pow_succ']
    apply mul_dvd_mul_left
    rcases S.binary_digit D (zero _) k j with hh|hh
    · rw [hh]; exact dvd_zero _
    exact dvd_trans (pow_dvd_pow _ (Nat.le_add_right _ _)) (ord.pure hh).dvd

omit [DecidableEq K] in
theorem background (q : Space g) : (2:ℤ)^(5*g+1) ∣ ∑ k, S.high D q k := by
  have he := S.high_total D
  rw [← sub_zero (∑ k, S.high D q k),← he,← sum_sub_distrib]
  apply dvd_sum
  intro k _
  rw [high,high,← sum_sub_distrib]
  exact dvd_sum fun _ _ => S.spread D _ _ _

end Strip

end A57.Spin
end
