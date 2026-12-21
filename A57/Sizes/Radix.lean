import A57.Sizes.Bounds

/-!
# When a product contributes to the selected digit
-/
set_option autoImplicit false
noncomputable section
namespace A57.Sizes
open Finset Matrix
open scoped Classical

variable {E : Type*} [Fintype E] {d : ℕ} (p : E → ℕ)

def place (d : ℕ) (i : E) := (d+1) ^ p i

def target (d : ℕ) := ∑ i, place p d i * d

theorem hit (hp : Function.Injective p)
    (x : E → ℕ) (hx : ∀ i, x i ≤ 2*d) :
    (∑ i, place p d i * x i) = target p d ↔ ∀ i, x i = d := by
  refine ⟨fun he => ?_,fun h => by simp only [h,target]⟩
  by_contra! hn
  let s := univ.filter (fun i => x i ≠ d)
  obtain ⟨i,hi,hm⟩ := s.exists_min_image p (by
    obtain ⟨j,hj⟩ := hn
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩)
  let b := (d : ℤ)+1
  let f (j : E) := b ^ p j * ((x j : ℤ) - d)
  have hz : (∑ j, f j) = 0 := by
    simp only [f,mul_sub,sum_sub_distrib]
    rw [sub_eq_zero]
    unfold target place at he
    unfold b
    exact_mod_cast he
  have hd : b ^ (p i + 1) ∣ ∑ j ∈ univ.erase i, f j := by
    refine dvd_sum fun j hj => ?_
    by_cases hjx : x j = d
    · simp [f,hjx]
    have hlt := lt_of_le_of_ne (hm j (mem_filter.mpr ⟨mem_univ _,hjx⟩))
      (fun h => (mem_erase.mp hj).1 (hp h.symm))
    exact dvd_mul_of_dvd_left (pow_dvd_pow b hlt) _
  have hb : b ≠ 0 := by unfold b; omega
  rw [sum_erase_eq_sub (mem_univ _),hz,zero_sub,dvd_neg,pow_succ] at hd
  have ha := Int.dvd_of_mul_dvd_mul_left (pow_ne_zero (p i) hb) hd
  have hn := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ha (by
    dsimp [b]
    have := hx i
    omega)
  exact (mem_filter.mp hi).2 (by omega)

def complement (m : E → ℕ) (d : ℕ) (i : E) : Fin (d+1) := ⟨d - m i,by omega⟩

def expo (m : E → ℕ) (a : E → Fin (d+1)) :=
  ∑ i, place p d i * (m i + (a i).val)

theorem hit_iff (hp : Function.Injective p) {m : E → ℕ} (hm : ∀ i, m i ≤ d)
    (a : E → Fin (d+1)) :
    expo p m a = target p d ↔ a = complement m d := by
  rw [expo,hit p hp _ (fun i => by have := (a i).isLt; have := hm i; omega)]
  constructor
  · intro h
    funext i
    apply Fin.ext
    change (a i).val = d - m i
    have := h i
    omega
  · rintro rfl i
    exact Nat.add_sub_of_le (hm i)

end A57.Sizes
end
