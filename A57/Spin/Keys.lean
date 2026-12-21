import A57.Spin.Carrier

/-!
# Decoding all frequencies from the energy
-/
set_option autoImplicit false
noncomputable section
namespace A57.Spin
open Finset Matrix
open scoped Classical

open A57.Witness A57.Witness.Word A57.Witness.Double
variable {l n m : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z]

namespace Carrier
variable (R : Carrier Z l)

variable (P : Paired l)

def light (c : Bool) (p : Core l) (i : Dir l) (b : Bool) :=
  R.halfSize * P.charge c p i b

def dark (p : Core l) (u : Z) (i : Dir l) := P.scale i p * R.response i u

def panel (x : Label Z l) :=
  let p := (pair (2*pairs l)).symm x.1
  if x.2 = R.base then Panel.flat (R.light P p.1 p.2)
  else Panel.bent (orientation p.2) (R.dark P p.2 x.2)

def energy (w : Spot (Label Z l) l) :=
  Panel.energy (R.offset w.1.1 w.1.2) (R.panel P w.1) w.2

theorem dark_ne (p : Core l) {u : Z} (hu : u ≠ R.base) (i : Dir l) :
    R.dark P p u i ≠ 0 := mul_ne_zero (P.nonzero _ _) (R.present i u hu)

def polarity (t : Side l) (p : Dir l × Bool) : ℤ :=
  low p.1 t * if p.2 then pm t.2 else 1

theorem polarity_abs (t : Side l) (p : Dir l × Bool) : |polarity t p| = 1 := by
  rw [polarity,abs_mul,low_abs,one_mul]
  split <;> simp

theorem polarity_inj {t w : Side l} (he : polarity t = polarity w) : t = w := by
  apply high_inj
  rintro (_|i)
  · exact congrFun he (none,true)
  · simpa [polarity,low,high] using congrFun he (some i,false)

def codeSum (P : Paired l) (c : Bool) (p : Core l) (t : Side l) :=
  ∑ j : Dir l × Bool, polarity t j * P.charge c p j.1 j.2

theorem sum_unique (P : Paired l) (c : Bool) (p : Core l) :
    Function.Injective (codeSum P c p) := by
  intro t w he
  refine polarity_inj (decode_signs (fun j : Dir l × Bool => tag j.1 j.2 + 1)
    (fun _ _ h => tag_inj l (Nat.add_right_cancel h)) (fun j => P.charge c p j.1 j.2) _ _
    (fun j => P.order c p j.1 j.2) (polarity_abs t) (polarity_abs w) he)

theorem low_formula (c : Bool) (p : Core l) (t : Side l) :
    R.energy P ((bit c p,R.base),t) =
      ((R.offset (bit c p) R.base + R.halfSize * codeSum P c p t : ℤ) : ℝ) := by
  have hs : (∑ i, Panel.trace (R.light P c p) t i) = R.halfSize * codeSum P c p t := by
    rw [codeSum,Fintype.sum_prod_type,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool]
    simp only [Panel.trace,light,polarity,if_true,Bool.false_eq_true,if_false]
    ring
  simp only [energy,panel,Panel.energy]
  exact congrArg (fun z : ℤ => ((R.offset (bit c p) R.base + z : ℤ) : ℝ)) hs

theorem decode_low (p q : Marker l) (t w : Side l)
    (he : R.energy P ((p,R.base),t) = R.energy P ((q,R.base),w)) :
    p = q ∧ t = w := by
  change Word (2*pairs l+1) at p q
  cases p
  cases q
  rename_i c p d q
  rw [R.low_formula,R.low_formula,Int.cast_inj] at he
  have hd : R.halfSize ∣ R.offset (bit c p) R.base - R.offset (bit d q) R.base :=
    ⟨codeSum P d q w - codeSum P c p t,by linarith⟩
  have hs : |R.offset (bit c p) R.base - R.offset (bit d q) R.base| < R.halfSize := by
    apply lt_of_le_of_lt (abs_sub _ _)
    linarith [R.small_offset (bit c p) R.base,R.small_offset (bit d q) R.base]
  have hp := R.offset_unique (sub_eq_zero.mp (small_multiple hd hs))
  obtain ⟨rfl,rfl⟩ := Word.bit.inj hp
  exact ⟨rfl,sum_unique _ _ _ (mul_left_cancel₀ R.positive.ne' (add_left_cancel he))⟩

theorem high_formula (c : Bool) (p : Core l) {u : Z} (hu : u ≠ R.base) (t : Side l) :
    R.energy P ((bit c p,u),t) = wave (code l) (R.offset (bit c p) u)
      (fun i => high i t * R.dark P p u i) := by
  simp only [energy,panel,if_neg hu,Panel.energy]
  rfl

theorem high_ne_low (p q : Marker l) {u : Z} (hu : u ≠ R.base) (t w : Side l) :
    R.energy P ((p,u),t) ≠ R.energy P ((q,R.base),w) := by
  change Word (2*pairs l+1) at p q
  cases p
  cases q
  rw [R.high_formula _ _ _ hu,R.low_formula]
  apply not_whole
  intro i
  exact mul_ne_zero (by have := high_abs i t; intro h; simp [h] at this) (R.dark_ne _ _ hu _)

theorem decode_high (p q : Marker l) {u v : Z} (hu : u ≠ R.base) (hv : v ≠ R.base)
    (t w : Side l) (he : R.energy P ((p,u),t) = R.energy P ((q,v),w)) :
    p = q ∧ u = v ∧ t = w := by
  change Word (2*pairs l+1) at p q
  cases p
  cases q
  rename_i c p d q
  rw [R.high_formula _ _ _ hu,R.high_formula _ _ _ hv] at he
  obtain ⟨hoff,hs⟩ := same_wave _ he
  have huv : u = v := by
    apply R.identify
    intro i
    have hh := congrArg abs (congrFun hs i)
    simp only [dark,abs_mul,high_abs,one_mul,P.magnitude] at hh
    exact mul_left_cancel₀ (by positivity : (2:ℤ)^short i ≠ 0) hh
  subst v
  obtain ⟨rfl,rfl⟩ := Word.bit.inj (R.offset_unique hoff)
  refine ⟨rfl,rfl,high_inj fun i => ?_⟩
  exact mul_right_cancel₀ (R.dark_ne _ _ hu i) (congrFun hs i)

theorem separate : Function.Injective (R.energy P) := by
  rintro ⟨⟨p,u⟩,t⟩ ⟨⟨q,v⟩,w⟩ he
  by_cases hu : u = R.base
  · subst u
    by_cases hv : v = R.base
    · subst v
      obtain ⟨rfl,rfl⟩ := R.decode_low P _ _ _ _ he
      rfl
    exact (R.high_ne_low P _ _ hv _ _ he.symm).elim
  by_cases hv : v = R.base
  · subst v
    exact (R.high_ne_low P _ _ hu _ _ he).elim
  obtain ⟨rfl,rfl,rfl⟩ := R.decode_high P _ _ hu hv _ _ he
  rfl

end Carrier

end A57.Spin
end
