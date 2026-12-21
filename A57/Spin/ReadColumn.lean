import A57.Spin.Sources

/-!
# Reading a key despite the response on the unit column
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

theorem center_zero : S.signal D (zero _) S.center = 0 := by
  rw [signal,tap,S.high_total,ite_self,high]
  simp [S.centered D]

theorem changed {k : K} (h : S.key k ≠ S.key S.center) (q : Space g) :
    S.signal D q k = - S.high D q k := by
  have hk : S.center ≠ k := by rintro rfl; exact h rfl
  rw [signal,tap,if_neg hk,zero_sub]

theorem leading {k : K} (h : S.key k ≠ S.key S.center) (q : Space g) :
    ord (5*g) (S.signal D q k) := by
  rw [S.changed D h]
  apply ord.neg
  unfold high
  apply minimal_term _ _ 0 (mem_univ _)
  · apply ord.pure
    simp [S.size,used,h,cost]
  · intro j _ hj
    have hn : 1 ≤ j.val := Nat.one_le_iff_ne_zero.mpr (fun he => hj (Fin.ext he))
    rcases S.binary_digit D q k j with he|he
    · rw [he]; exact dvd_zero _
    exact dvd_trans (pow_dvd_pow _ (show 5*g+1 ≤ 5*g+2*j.val by omega)) (ord.pure he).dvd

omit [Fintype K] [DecidableEq K] in
theorem silent {k : K} (h : S.key k = S.key S.center) (q : Space g) :
    S.high D q k = 0 := by
  apply sum_eq_zero
  intro j _
  rw [S.zero_iff]
  simp [writeAt,used,h]

theorem unchanged (q : Space g) (k : K) :
    (2:ℤ)^(5*g+1) ∣ S.signal D q k ↔ S.key k = S.key S.center := by
  constructor
  · intro hd
    by_contra hn
    have := (S.leading D hn q).bound hd
    omega
  · intro h
    rw [signal,tap,S.silent D h,sub_zero]
    split
    · exact S.background D q
    · exact dvd_zero _

theorem read (q r : Space g) (k m : K)
    (he : |S.signal D q k| = |S.signal D r m|) : S.key k = S.key m := by
  have hh : (2:ℤ)^(5*g+1) ∣ |S.signal D q k| ↔ (2:ℤ)^(5*g+1) ∣ |S.signal D r m| := by
    rw [he]
  simp only [dvd_abs,S.unchanged] at hh
  by_cases hk : S.key k = S.key S.center
  · exact hk.trans (hh.mp hk).symm
  have hm := mt hh.mpr hk
  rw [S.changed D hk,S.changed D hm,abs_neg,abs_neg] at he
  apply S.indicator
  intro j
  have hr := digits (S.binary_digit D q k) (S.binary_digit D r m) he j
  rw [S.zero_iff,S.zero_iff] at hr
  exact Bool.eq_iff_iff.mpr (by simpa using not_iff_not.mpr hr)

end Strip

end A57.Spin
end
