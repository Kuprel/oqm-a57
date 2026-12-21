import Witness.Secondary
import Witness.Valuations

/-!
# Recovering an active frequency

The discriminant determines both magnitudes. The parity of the second
resolves the ambiguity in the signed trace. The first then supplies
the second digit sum on the unknown suffix.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset
namespace Double
variable {r c : ℕ}

variable {a : ℕ}

theorem number_bound (p : Twin a) (t : Aux) {s : ℤ} (hs' : |s| = 1) :
    |number p t s| < 2^(a+2) := by
  rcases p with ⟨x,y⟩
  have hs := score_bound y x
  rw [abs_lt] at hs
  have ht := delta_cases t
  have hp : 0 < (2:ℤ)^a := by positivity
  rw [number,dot,Word.symmetric x y,pow_add,abs_lt]
  split
  · rcases unit_cases hs' with h|h <;> rw [h] <;> norm_num <;> omega
  · rcases score_cases y x with ⟨_,_,h⟩|⟨_,h⟩|⟨_,h⟩ <;>
      rw [h] <;> norm_num <;> omega

theorem number_odd (p : Twin a) (t : Aux) (s : ℤ) : number p t s % 2 = 1 := by
  cases a with
  | zero => simp only [number,if_true,mul_assoc]; omega
  | succ a =>
    simp only [number,Nat.succ_ne_zero,if_false,pow_succ',mul_assoc]
    omega

theorem test_bits {s : Label c → ℤ} (hs : ∀ l, |s l| = 1) (x : Flags c) :
    testValue s x % 2 = delta x.1 := by
  unfold testValue
  rcases unit_cases (hs none) with h|h <;> rw [h] <;>
    rcases delta_cases x.1 with e|e <;> rw [e] <;> omega

theorem test_delta {s z : Label c → ℤ} (hs : ∀ l, |s l| = 1) (hz : ∀ l, |z l| = 1)
    {x y : Flags c} (e : |testValue s x| = |testValue z y|) : delta x.1 = delta y.1 := by
  rw [← test_bits hs x,← test_bits hz y]
  rcases abs_eq_abs.mp e with h|h <;> omega

theorem test_formula (s : Label c → ℤ) (x : Flags c) :
    testValue s x = s none * delta x.1 + 2 * (s (some 0) +
      2 * read (fun i : Fin (c+2) => s (some i.succ)) (join x.1 x.2)) := by
  unfold testValue
  rw [weighted_step]
  simp only [offset_zero,char_end,mul_one,offset_succ]
  rfl

theorem test_flags {s : Label c → ℤ} (hs : ∀ l, |s l| = 1)
    {x y : Flags c} (e : |testValue s x| = |testValue s y|) : x = y := by
  have hd := test_delta hs hs e
  let w : Fin (c+2) → ℤ := fun i => s (some i.succ)
  have hw (i) : |w i| = 1 := hs _
  have ho (v : Word (c+2)) : read w v % 2 = 1 := by
    apply weighted_odd
    intro i
    simp [abs_mul,hw]
  rw [test_formula,test_formula,hd] at e
  have eq : read w (join x.1 x.2) = read w (join y.1 y.2) := by
    have hx := ho (join x.1 x.2)
    have hy := ho (join y.1 y.2)
    have hh := unit_cases (hs none)
    have ha := unit_cases (hs (some 0))
    unfold w at *
    rcases delta_cases y.1 with h|h <;> rw [h] at e <;>
      rcases abs_eq_abs.mp e with ht|ht <;> omega
  exact (together c 2).injective (read_eq hw (by
    change (2:ℤ)^(c+2+1) ∣ read w (join x.1 x.2) - read w (join y.1 y.2)
    rw [eq,sub_self]; exact dvd_zero _))

theorem number_pair {p q : Twin a} {x y : Aux} {s t : ℤ}
    (hp : score p.1 p.2 = score q.1 q.2)
    (hd : delta x = delta y) (hn : |number p x s| = |number q y t|) : p = q := by
  cases a with
  | zero =>
    rcases p with ⟨u,v⟩
    rcases q with ⟨i,j⟩
    cases u
    cases v
    cases i
    cases j
    rfl
  | succ a =>
    have hc : dot p = dot q := score_phase hp
    simp only [number,Nat.succ_ne_zero,if_false,hc,hd,pow_succ',mul_assoc] at hn
    have ht : score p.2 p.1 = score q.2 q.1 := by
      rcases abs_eq_abs.mp hn with h|h <;> omega
    exact Prod.ext (scores hp ht).1 (scores hp ht).2

def transcript (u : Core r) :=
  4 * score u.1.1 u.1.2 - 2^(r+2) * dot u.1 * delta u.2

theorem same_score {u v : Core r} (hd : delta u.2 = delta v.2)
    (e : transcript u = transcript v) : score u.1.1 u.1.2 = score v.1.1 v.1.2 := by
  have hu := score_bound u.1.1 u.1.2
  have hv := score_bound v.1.1 v.1.2
  rw [abs_lt] at hu hv
  simp only [transcript,hd,dot,pow_add] at e
  rcases delta_cases v.2 with h|h <;> rw [h] at e
  · simp only [mul_zero,sub_zero] at e
    omega
  · rcases score_cases u.1.1 u.1.2 with ⟨_,_,f⟩|⟨_,f⟩|⟨_,f⟩ <;>
      rcases score_cases v.1.1 v.1.2 with ⟨_,_,g⟩|⟨_,g⟩|⟨_,g⟩ <;>
      rw [f,g] at e <;> norm_num at e <;> omega

theorem twice_base (a : ℕ) : a+4 ≤ 2*base a := by unfold base; omega

theorem primary_odd (i : Fin r) (u : Core r) : primaryValue i u % 2 = 1 :=
  number_odd _ _ _

theorem primary_bound (i : Fin r) (u : Core r) :
    |primaryValue i u| < 2^(after i+2) := number_bound _ _ (char_abs _ _)

namespace Design
variable (B : Design r c)

def reduced (i : Fin r) (u : Site r c) : ℤ :=
  primaryValue i u.1 ^ 2 + 2^(2*base (after i)) * B.secondaryValue i u ^ 2

theorem reduced_odd (i : Fin r) (u : Site r c) : B.reduced i u % 2 = 1 := by
  have hs := odd_mul (primary_odd i u.1) (primary_odd i u.1)
  have he : 2 ∣ 2^(2*base (after i)) * B.secondaryValue i u ^ 2 :=
    dvd_mul_of_dvd_left (dvd_pow_self _ (by have := twice_base (after i); omega)) _
  unfold reduced
  rw [← sq] at hs
  omega

theorem magnitudes {i : Fin r} {u v : Site r c}
    (e : B.reduced i u = B.reduced i v) :
    |primaryValue i u.1| = |primaryValue i v.1| ∧
    |B.secondaryValue i u| = |B.secondaryValue i v| := by
  have h : (2:ℤ)^((after i+2)+2) ∣ primaryValue i u.1 ^ 2 - primaryValue i v.1 ^ 2 := by
    apply dvd_trans (pow_dvd_pow _ (twice_base (after i)))
    refine ⟨B.secondaryValue i v ^ 2 - B.secondaryValue i u ^ 2,?_⟩
    unfold reduced at e
    linear_combination e
  have hi := square_lift (primary_odd i u.1) (primary_odd i v.1)
    (primary_bound i u.1) (primary_bound i v.1) h
  refine ⟨hi,?_⟩
  have he := congrArg (fun x : ℤ => x^2) hi
  simp only [sq_abs] at he
  unfold reduced at e
  rw [he,add_right_inj,mul_right_inj' (by positivity)] at e
  exact abs_eq_abs.mpr (sq_eq_sq_iff_eq_or_eq_neg.mp e)

theorem read_back {i : Fin r} {u v : Site r c}
    (hu : firstOne u.1.1.1 = i.val) (hv : firstOne v.1.1.1 = i.val)
    (ht : transcript u.1 = transcript v.1)
    (e : B.reduced i u = B.reduced i v) : u = v := by
  obtain ⟨hx,hk⟩ := B.magnitudes e
  have hd := test_delta (B.coeff_abs i u.1.1) (B.coeff_abs i v.1.1) hk
  have hs := same_score (u := u.1) (v := v.1) hd ht
  have hp := ((at_first _ i).mp hu).trans ((at_first _ i).mp hv).symm
  obtain ⟨hq,hw⟩ := cut_score (split_eq i) hp hs
  have he := number_pair (p := ((divide i u.1.1.1).2,(divide i u.1.1.2).2))
    (q := ((divide i v.1.1.1).2,(divide i v.1.1.2).2)) hw hd
    (s := primaryPhase i u.1.1.2) (t := primaryPhase i v.1.1.2) hx
  have h1 : u.1.1.1 = v.1.1.1 := (divide i).injective (Prod.ext hp (Prod.mk.inj he).1)
  have h2 : u.1.1.2 = v.1.1.2 := (divide i).injective (Prod.ext hq (Prod.mk.inj he).2)
  have h := Prod.ext h1 h2
  unfold secondaryValue at hk
  rw [h] at hk
  have hf := test_flags (B.coeff_abs i v.1.1) hk
  unfold flags at hf
  exact Prod.ext (Prod.ext h (Prod.mk.inj hf).1) (Prod.mk.inj hf).2

end Design

end Double
end A57.Witness
end
