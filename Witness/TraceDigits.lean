import Witness.Pulses

/-!
# Recovering the integer blocks

Each coefficient is a known odd integer times an unknown sign. Four
low bits suffice when the auxiliary frequency is zero. Otherwise the
whole sum is available.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset
namespace Double
variable {r c : ℕ}

variable {n k : ℕ}

def series (s f : Fin n → ℤ) := weighted fun i => s i * f i

theorem series_even (s : Fin n → ℤ) {f g : Fin n → ℤ}
    (hf : ∀ i, |f i| = 1) (hg : ∀ i, |g i| = 1) :
    2 ∣ series s f - series s g := by
  cases n with
  | zero => simp [series,weighted]
  | succ n =>
    unfold series
    rw [weighted_step,weighted_step (fun i => s i * g i)]
    rcases unit_cases (hf 0) with h|h <;> rcases unit_cases (hg 0) with e|e <;>
      rw [h,e] <;> simp only [mul_one,mul_neg] <;> omega

theorem series_prefix {s f g : Fin n → ℤ} (hs : ∀ i, s i % 2 = 1)
    (hf : ∀ i, |f i| = 1) (hg : ∀ i, |g i| = 1)
    (e : (2:ℤ)^(k+1) ∣ series s f - series s g) :
    ∀ i : Fin n, i.val < k → f i = g i := by
  induction n generalizing k with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    cases k with
    | zero => intro i h; omega
    | succ k =>
      let a : Fin n → ℤ := fun i => s i.succ
      let b : Fin n → ℤ := fun i => f i.succ
      let d : Fin n → ℤ := fun i => g i.succ
      have hb (i) : |b i| = 1 := hf _
      have hd (i) : |d i| = 1 := hg _
      unfold series at e
      rw [weighted_step,weighted_step (fun i => s i * g i)] at e
      change (2:ℤ)^(k+1+1) ∣ (s 0*f 0 + 2*series a b) - (s 0*g 0 + 2*series a d) at e
      have h4 := dvd_trans (pow_dvd_pow (2:ℤ) (show 2 ≤ k+1+1 by omega)) e
      have h0 : f 0 = g 0 := by
        have he := series_even a hb hd
        have hw : (2:ℤ)^2 ∣ s 0 * (f 0-g 0) := by
          rw [mul_sub]
          norm_num at h4 ⊢
          omega
        have hh := cancel_odd (hs 0) hw
        have := unit_cases (hf 0)
        have := unit_cases (hg 0)
        norm_num at hh
        omega
      rw [h0,add_sub_add_left_eq_sub,← mul_sub,pow_succ'] at e
      have ht := ih (s := a) (fun i => hs _) hb hd
        ((mul_dvd_mul_iff_left (show (2:ℤ) ≠ 0 by decide)).mp e)
      intro i hi
      cases i using Fin.cases with
      | zero => exact h0
      | succ i => exact ht i (by rw [Fin.val_succ] at hi; omega)

theorem signature_header {u v : Flags c}
    (e : ∀ i : Digit c, i.val < c → signature u i = signature v i) : u.2 = v.2 := by
  apply phase_axes
  intro i
  have h := e ⟨i.val,by omega⟩ i.isLt
  simpa [signature,point,timeBit,i.isLt] using h

theorem signature_inj {u v : Flags c}
    (e : ∀ i : Digit c, signature u i = signature v i) : u = v := by
  have hp := signature_header (fun i _ => e i)
  refine Prod.ext (phase_axes ?_) hp
  intro i
  have h := e ⟨c+i.val,by omega⟩
  have he : ¬ c+i.val < c := by omega
  have ht : (⟨c+i.val-c,by omega⟩ : Fin 2) = i := Fin.ext (by simp)
  have hn : char v.2 (face c false) ≠ 0 := by
    rcases char_sign v.2 (face c false) with h|h <;> omega
  apply mul_left_cancel₀ hn
  simpa only [signature,point,timeBit,dif_neg he,ht,hp] using h

theorem zero_score (x : Word r) : 0 ≤ score (zero r) x ∧ score (zero r) x < 2^r := by
  have h := score_bound (zero r) x
  rw [abs_lt] at h
  rcases score_cases (zero r) x with ⟨_,_,_⟩|⟨_,_⟩|⟨_,he⟩ <;> first | omega | simp at he

namespace Design
variable (B : Design r c)

def recorded (u : Site r c) :=
  4 * score (zero r) u.1.1.2 + modulus r * (B.message u - delta u.1.2)

theorem recorded_equal {u v : Site r c} {b d : ℤ}
    (e : B.recorded u + modulus r * 16 * b = B.recorded v + modulus r * 16 * d) :
    u.1.1.2 = v.1.1.2 ∧ B.message u - delta u.1.2 + 16*b =
      B.message v - delta v.1.2 + 16*d := by
  let x := score (zero r) u.1.1.2
  let y := score (zero r) v.1.1.2
  let s := B.message u - delta u.1.2 + 16*b
  let t := B.message v - delta v.1.2 + 16*d
  have h : x - y = 2^r * (t-s) := by
    unfold x y s t
    unfold recorded modulus at e
    rw [pow_add] at e
    apply mul_left_cancel₀ (a := (4:ℤ)) (by decide)
    linear_combination e
  have hx : 0 ≤ x ∧ x < 2^r := zero_score _
  have hy : 0 ≤ y ∧ y < 2^r := zero_score _
  have hz := small_multiple (show (2:ℤ)^r ∣ x-y from ⟨_,h⟩) (by rw [abs_lt]; omega)
  rw [hz,eq_comm,mul_eq_zero] at h
  exact ⟨score_inj _ (sub_eq_zero.mp hz),(sub_eq_zero.mp
    (h.resolve_left (by positivity))).symm⟩

theorem recorded_rest {u v : Site r c} {b d : ℤ}
    (hu : u.1.1.1 = zero _) (hv : v.1.1.1 = zero _)
    (hb : u.1.2 ≠ zero _ → b = 0) (hd : v.1.2 ≠ zero _ → d = 0)
    (e : B.recorded u + modulus r * 16 * b = B.recorded v + modulus r * 16 * d) : u = v := by
  obtain ⟨hz,he⟩ := B.recorded_equal e
  let s := B.strength v.1.1.2
  let f := signature (flags u)
  let g := signature (flags v)
  unfold message at he
  rw [hz] at he
  change series s f - delta u.1.2 + 16*b = series s g - delta v.1.2 + 16*d at he
  have hf (i) : |f i| = 1 := signature_abs _ _
  have hg (i) : |g i| = 1 := signature_abs _ _
  have hs (i) : s i % 2 = 1 := B.strength_odd _ _
  have hm := series_even s hf hg
  have hδ : delta u.1.2 = delta v.1.2 := by
    have := delta_cases u.1.2
    have := delta_cases v.1.2
    omega
  have ha : flags u = flags v := by
    by_cases ht : u.1.2 = zero _
    · have ht' : v.1.2 = zero _ := by
        by_contra hn
        simp [delta,ht,hn] at hδ
      have hh : (2:ℤ)^(c+1) ∣ series s f - series s g := by
        apply dvd_trans (pow_dvd_pow _ (show c+1 ≤ 4 by have := B.short; omega))
        norm_num
        omega
      exact Prod.ext (ht.trans ht'.symm) (signature_header (series_prefix hs hf hg hh))
    · have ht' : v.1.2 ≠ zero _ := by
        intro hn
        simp [delta,ht,hn] at hδ
      have ht1 := hb ht
      have ht2 := hd ht'
      have h : series s f - series s g = 0 := by omega
      apply signature_inj
      intro i
      exact series_prefix (k := c+2) hs hf hg (by rw [h]; exact dvd_zero _) i i.isLt
  unfold flags at ha
  exact Prod.ext (Prod.ext (Prod.ext (hu.trans hv.symm) hz) (Prod.mk.inj ha).1)
    (Prod.mk.inj ha).2

end Design

end Double
end A57.Witness
end
