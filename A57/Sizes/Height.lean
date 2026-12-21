import A57.Sizes.Bounds

/-!
# Uniform bounds for all coefficients of the three determinants
-/
set_option autoImplicit false
noncomputable section
namespace A57.Sizes
open Finset Matrix
open scoped Classical

variable {E I J : Type*} [Fintype E] {d h : ℕ}
namespace Bound

theorem sum_le (s : Finset I) (f : I → Fn E)
    (hf : ∀ i ∈ s, Bound d h (f i)) :
    Bound d (s.card*h) (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using (const 0 (E := E)).raise (Nat.zero_le d) le_rfl
  | @insert u s hu ih =>
    rw [card_insert_of_notMem hu,add_comm s.card,add_mul,one_mul]
    simp only [sum_insert hu]
    exact (hf u (mem_insert_self _ _)).add (ih (fun i hi => hf i (mem_insert_of_mem hi)))

theorem prod_le (s : Finset I) (f : I → Fn E)
    (hf : ∀ i ∈ s, Bound d h (f i)) :
    Bound (d*s.card) (h^s.card) (fun x => ∏ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using const 1 (E := E)
  | @insert u s hu ih =>
    rw [card_insert_of_notMem hu,add_comm s.card,mul_add,mul_one,pow_add,pow_one]
    simp only [prod_insert hu]
    exact (hf u (mem_insert_self _ _)).mul (ih (fun i hi => hf i (mem_insert_of_mem hi)))

variable [Fintype I] [DecidableEq I]
theorem det (M : (E → ℤ) → Matrix I I ℤ)
    (hf : ∀ i j, Bound d h (fun x => M x i j)) :
    Bound (d*Fintype.card I) ((Fintype.card I).factorial*h^Fintype.card I)
      (fun x => (M x).det) := by
  simp only [Matrix.det_apply',Int.cast_id]
  rw [← Fintype.card_perm,← card_univ (α := Equiv.Perm I)]
  apply sum_le
  intro σ _
  have ht := prod_le univ (fun i x => M x (σ i) i) (fun i _ => hf _ _)
  rw [card_univ] at ht
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e
  · simpa [e] using ht
  · simpa [e] using ht.neg

end Bound

/-- This quantity only uses the common bound on both matrix dimensions. -/
def cap (N : ℕ) := 2^N * (N.factorial * (4*N)^N)

variable [Fintype I] [DecidableEq I] [Fintype J]
theorem volume_bound (M : (E → ℤ) → Matrix I J ℤ) {N : ℕ}
    (hN : 1 ≤ N) (hi : Fintype.card I ≤ N) (hj : Fintype.card J ≤ N)
    (hm : ∀ i j, Bound 1 2 (fun x => M x i j)) (k : ℕ) :
    Bound (2*N) (cap N) (fun x => volume (M x) k) := by
  have hh (i j : I) : Bound 2 (4*N) (fun x => (M x * (M x)ᵀ) i j) := by
    have ht := Bound.sum_le univ (fun a x => M x i a * M x j a)
      (fun a _ => (hm i a).mul (hm j a))
    rw [card_univ] at ht
    exact ht.raise le_rfl (by omega)
  let s := (univ : Finset I).powersetCard k
  have hs : s.card ≤ 2^N := by
    have he : s ⊆ univ.powerset :=
      fun t ht => mem_powerset.mpr (mem_powersetCard.mp ht).1
    have ht := card_le_card he
    rw [card_powerset,card_univ] at ht
    exact ht.trans (Nat.pow_le_pow_right (by decide) hi)
  unfold cap volume
  refine (Bound.sum_le s (fun t x =>
    ((M x * (M x)ᵀ).submatrix (Subtype.val : t → I) (Subtype.val : t → I)).det)
    (d := 2*N) (h := N.factorial * (4*N)^N) ?_).raise le_rfl (Nat.mul_le_mul_right _ hs)
  intro t _
  have ht : Fintype.card t ≤ N := by rw [Fintype.card_coe]; exact t.card_le_univ.trans hi
  refine (Bound.det (fun x => (M x * (M x)ᵀ).submatrix
    (Subtype.val : t → I) (Subtype.val : t → I)) (fun i j => hh i j)).raise
    (Nat.mul_le_mul_left _ ht) ?_
  exact Nat.mul_le_mul (Nat.factorial_le ht) (Nat.pow_le_pow_right (by omega) ht)

end A57.Sizes
end
