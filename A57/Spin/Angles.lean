import A57.Spin.Flips

/-!
# Reading the signs of a product of complex factors
-/
set_option autoImplicit false
noncomputable section
namespace A57.Spin
open Finset Matrix
open scoped Classical

open scoped ComplexConjugate

def rotor (n : ℕ) (b : Bool) : ℂ := ⟨1,pm b * (step n : ℝ)⟩

@[simp] theorem rotor_re (n : ℕ) (b : Bool) : (rotor n b).re = 1 := rfl
@[simp] theorem rotor_im (n : ℕ) (b : Bool) :
    (rotor n b).im = (pm b : ℝ) * (step n : ℝ) := rfl
@[simp] theorem rotor_ne (n : ℕ) (b : Bool) : rotor n b ≠ 0 :=
  fun e => one_ne_zero (α := ℝ) (congrArg Complex.re e)

theorem rotor_conj (n : ℕ) (b : Bool) : conj (rotor n b) = rotor n (!b) := by
  apply Complex.ext <;> cases b <;> simp [pm]

theorem step_four (i : ℕ) : 4 ∣ step i := by
  have he : 2^1 ≤ (2:ℕ)^(i+1) := Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.pow_dvd_pow 2 he

theorem step_gap {i j : ℕ} (h : i < j) : 4 * step i ∣ step j := by
  have hs : 2^(i+1+1) ≤ (2:ℕ)^(j+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have he : 2^1 ≤ (2:ℕ)^(i+1) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ] at hs
  change 2^2 * 2^(2^(i+1)) ∣ 2^(2^(j+1))
  rw [← pow_add]
  exact Nat.pow_dvd_pow 2 (by omega)

variable {I : Type} (k : I ↪ ℕ)

def turn (b : I → Bool) (s : Finset I) := ∏ i ∈ s, rotor (k i) (b i)

theorem coarse (b : I → Bool) (s : Finset I) (N : ℕ)
    (h : ∀ i ∈ s, N ∣ step (k i)) :
    ∃ a c : ℤ, (turn k b s).re = 1 + (N:ℝ) * a ∧ (turn k b s).im = (N:ℝ) * c := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,0,by simp [turn],by simp [turn]⟩
  | @insert i s hi ih =>
    obtain ⟨a,c,ha,hc⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    obtain ⟨d,hd⟩ := h i (mem_insert_self _ _)
    have ht : turn k b (insert i s) = rotor (k i) (b i) * turn k b s := prod_insert hi
    refine ⟨a - pm (b i) * d * N * c,c + pm (b i) * d * (1 + N * a),?_,?_⟩ <;>
      simp only [ht,Complex.mul_re,Complex.mul_im,rotor_re,rotor_im,ha,hc,hd] <;>
      push_cast <;> ring

theorem read_min (b : I → Bool) (s : Finset I) (i : I)
    (hi : i ∈ s) (hm : ∀ j ∈ s, k i ≤ k j) :
    ∃ a : ℤ, (turn k b s).im = (step (k i) : ℝ) * ((pm (b i) + 4 * a : ℤ) : ℝ) := by
  have hg (j) (hj : j ∈ s.erase i) : 4 * step (k i) ∣ step (k j) :=
    step_gap (lt_of_le_of_ne (hm j (mem_erase.mp hj).2)
      (fun e => (mem_erase.mp hj).1 (k.injective e.symm)))
  obtain ⟨a,c,ha,hc⟩ := coarse k b _ _ hg
  refine ⟨c + pm (b i) * step (k i) * a,?_⟩
  have ht : turn k b s = rotor (k i) (b i) * turn k b (s.erase i) :=
    (mul_prod_erase _ _ hi).symm
  rw [ht,Complex.mul_im,rotor_re,rotor_im,ha,hc]
  push_cast
  ring

theorem read_turn (b d : I → Bool) (s : Finset I) (he : turn k b s = turn k d s) :
    ∀ i ∈ s, b i = d i := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro j hj
    obtain ⟨i,hi,hm⟩ := s.exists_min_image k ⟨j,hj⟩
    obtain ⟨a,ha⟩ := read_min k b s i hi hm
    obtain ⟨c,hc⟩ := read_min k d s i hi hm
    rw [he,hc] at ha
    have h0 : (step (k i):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (step_pos _).ne'
    have ht : pm (d i) + 4*c = pm (b i) + 4*a := Int.cast_injective (mul_left_cancel₀ h0 ha)
    have hsame : b i = d i := by
      cases hb : b i <;> cases hd : d i <;> simp [hb,hd,pm] at ht ⊢ <;> omega
    by_cases hji : j = i
    · exact hji ▸ hsame
    apply ih (s.erase i) (erase_ssubset hi) _ j (mem_erase.mpr ⟨hji,hj⟩)
    unfold turn at he
    rw [← mul_prod_erase s _ hi,← mul_prod_erase s (fun l => rotor (k l) (d l)) hi,hsame] at he
    exact mul_left_cancel₀ (rotor_ne _ _) he

end A57.Spin
end
