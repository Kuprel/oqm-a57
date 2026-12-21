import Witness.Valuations
import A57.Spin.Directions

/-!
# Separated powers of two and signed sums
-/
set_option autoImplicit false
noncomputable section
namespace A57.Spin
open Finset Matrix
open scoped Classical

open A57.Witness A57.Witness.Double A57.Witness.Word
variable {l n m d g a b : ℕ}

/-- Exact exponent of two, with the zero case excluded. -/
def ord (a : ℕ) (x : ℤ) := ∃ k : ℤ, k%2=1 ∧ x=2^a*k

namespace ord
variable {x y : ℤ}

theorem ne (h : ord a x) : x ≠ 0 := by
  obtain ⟨k,hk,rfl⟩ := h
  exact mul_ne_zero (by positivity) (by omega)

theorem dvd (h : ord a x) : (2:ℤ)^a ∣ x := by
  obtain ⟨k,_,rfl⟩ := h
  exact dvd_mul_right _ _

theorem bound (h : ord a x) (hd : (2:ℤ)^b ∣ x) : b ≤ a := by
  obtain ⟨k,hk,rfl⟩ := h
  obtain ⟨u,hu⟩ := hd
  exact valuation_le hk hu

theorem neg (h : ord a x) : ord a (-x) := by
  obtain ⟨k,hk,rfl⟩ := h
  exact ⟨-k,by omega,by ring⟩

theorem times (h : ord a x) (hy : ord b y) : ord (a+b) (x*y) := by
  obtain ⟨k,hk,rfl⟩ := h
  obtain ⟨t,ht,rfl⟩ := hy
  exact ⟨k*t,odd_mul hk ht,by rw [pow_add]; ring⟩

theorem sign (h : ord a x) (hy : |y|=1) : ord a (y*x) := by
  rcases unit_cases hy with e|e <;> simp [e,h,h.neg]

theorem twice (h : ord a x) : ord (a+1) (2*x) := by
  obtain ⟨k,hk,rfl⟩ := h
  exact ⟨k,hk,by rw [pow_succ',mul_assoc]⟩

theorem half (h : ord (a+1) (2*x)) : ord a x := by
  obtain ⟨k,hk,he⟩ := h
  rw [pow_succ',mul_assoc] at he
  exact ⟨k,hk,mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0) he⟩

theorem add_high (h : ord a x) (hd : (2:ℤ)^(a+1) ∣ y) : ord a (x+y) := by
  obtain ⟨k,hk,rfl⟩ := h
  obtain ⟨u,rfl⟩ := hd
  exact ⟨k+2*u,by omega,by rw [pow_succ]; ring⟩

theorem pure (h : |x|=2^a) : ord a x := by
  rcases (abs_eq (by positivity : (0:ℤ) ≤ 2^a)).mp h with e|e
  · exact ⟨1,rfl,by rw [e,mul_one]⟩
  · exact ⟨-1,rfl,by rw [e,mul_neg_one]⟩

theorem pair (h : ord a x) (h1 : |y|=1) {z : ℤ} (h2 : |z|=1) (hne : y ≠ z) :
    ord (a+1) ((y-z)*x) := by
  have he : y-z = 2 ∨ y-z = -2 := by
    rcases unit_cases h1 with e|e <;> rcases unit_cases h2 with f|f <;> omega
  rcases he with e|e
  · rw [e]; exact h.twice
  · rw [e,neg_mul]; exact h.twice.neg

end ord

variable {I : Type}

theorem minimal_term (s : Finset I) (f : I → ℤ) (i : I) (hi : i ∈ s)
    (ht : ord a (f i)) (h : ∀ j ∈ s, j ≠ i → (2:ℤ)^(a+1) ∣ f j) :
    ord a (∑ j ∈ s, f j) := by
  rw [← add_sum_erase s f hi]
  exact ht.add_high (dvd_sum fun j hj => h j (mem_of_mem_erase hj) (mem_erase.mp hj).1)

theorem order_sum (s : Finset I) (f : I → ℤ)
    (h : ∀ i ∈ s, f i ≠ 0 → ∃ a < b, ord a (f i))
    (hd : ∀ i ∈ s, ∀ j ∈ s, ∀ a, ord a (f i) → ord a (f j) → i = j)
    (hn : ∃ i ∈ s, f i ≠ 0) : ∃ a < b, ord a (∑ j ∈ s, f j) := by
  let u := (range b).filter fun a => ∃ i ∈ s, ord a (f i)
  have hu : u.Nonempty := by
    obtain ⟨i,hi,hf⟩ := hn
    obtain ⟨a,ha,ht⟩ := h i hi hf
    exact ⟨a,mem_filter.mpr ⟨mem_range.mpr ha,i,hi,ht⟩⟩
  obtain ⟨hb,i,hi,ht⟩ := mem_filter.mp (min'_mem u hu)
  refine ⟨u.min' hu,mem_range.mp hb,minimal_term s f i hi ht ?_⟩
  intro j hj he
  by_cases hf : f j = 0
  · rw [hf]; exact dvd_zero _
  obtain ⟨a,ha,hj'⟩ := h j hj hf
  have ha' := min'_le u a (mem_filter.mpr ⟨mem_range.mpr ha,j,hj,hj'⟩)
  have hn' : u.min' hu ≠ a := fun hh => he (hd j hj i hi a hj' (hh ▸ ht))
  exact dvd_trans (pow_dvd_pow 2 (show u.min' hu+1 ≤ a by omega)) hj'.dvd

theorem ord.unique {x : ℤ} (h : ord a x) (h' : ord b x) : a=b :=
  le_antisymm (h'.bound h.dvd) (h.bound h'.dvd)

theorem decode_signs [Fintype I] (e : I → ℕ) (he : Function.Injective e)
    (x y z : I → ℤ) (hx : ∀ i, ord (e i) (x i))
    (hy : ∀ i, |y i|=1) (hz : ∀ i, |z i|=1)
    (hs : (∑ i, y i*x i) = ∑ i, z i*x i) : y=z := by
  by_contra hn
  have hh : ∃ i, y i ≠ z i := Function.ne_iff.mp hn
  let s := univ.filter fun i => y i ≠ z i
  have ht : s.Nonempty := by simpa [s,Finset.Nonempty] using hh
  obtain ⟨i,hi,hm⟩ := s.exists_min_image e ht
  rw [← sub_eq_zero,← sum_sub_distrib] at hs
  simp_rw [← sub_mul] at hs
  refine (minimal_term univ (fun j => (y j-z j)*x j) i (mem_univ _)
    ((hx i).pair (hy i) (hz i) (mem_filter.mp hi).2) ?_).ne hs
  intro j _ hj
  by_cases hd : y j = z j
  · simp [hd]
  have he' : e i < e j := lt_of_le_of_ne (hm j (mem_filter.mpr ⟨mem_univ _,hd⟩))
    fun h => hj (he h).symm
  exact dvd_trans (pow_dvd_pow 2 (show e i+1+1 ≤ e j+1 by omega))
    ((hx j).pair (hy j) (hz j) hd).dvd

end A57.Spin
end
