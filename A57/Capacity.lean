import A57.SeedPlaces

/-!
# Capacity of one field at a level

Project a row to a block of coordinates. Each other row at the same
level is proportional there by a sign. The total squared projection
on orthonormal rows bounds the size of the level before any subgroup
has to be chosen.
-/

set_option autoImplicit false
noncomputable section
namespace A57.Order
open Matrix Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem block_mass (Q : Matrix V V ℝ) (ho : Qᵀ*Q = 1) (u : V) (U I : Finset V)
    (h : ∀ v ∈ U, ∃ w : ℝ, w^2 = 1 ∧ ∀ i ∈ I, Q v i = w * Q u i) :
    (U.card:ℝ) * (∑ i ∈ I, (Q u i)^2) ≤ 1 := by
  let x := fun i => if i ∈ I then Q u i else 0
  let a := ∑ i ∈ I, (Q u i)^2
  have hh : (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) = a := by
    rw [dotProduct_mulVec,← mulVec_transpose,mulVec_mulVec,ho,one_mulVec]
    simp [x,dotProduct,a,sq]
  have eq (v : V) (hv : v ∈ U) : (Q *ᵥ x) v ^ 2 = a ^ 2 := by
    obtain ⟨w,hw,hv⟩ := h v hv
    have he : (Q *ᵥ x) v = w * a := by
      simp only [mulVec,dotProduct,x,mul_ite,mul_zero,← Finset.sum_filter,a,mul_sum]
      exact sum_congr (by ext; simp) fun i hi => by rw [hv i hi]; ring
    rw [he,mul_pow,hw,one_mul]
  have bound : (U.card:ℝ)*a^2 ≤ a := calc
    _ = ∑ v ∈ U, (Q *ᵥ x) v ^ 2 := by rw [sum_congr rfl eq,sum_const,nsmul_eq_mul]
    _ ≤ ∑ v, (Q *ᵥ x) v ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ = a := by simpa only [dotProduct,sq] using hh
  have ha : 0 ≤ a := sum_nonneg fun _ _ => sq_nonneg _
  rcases ha.eq_or_lt with he|hp
  · change _ * a ≤ _
    rw [← he,mul_zero]
    norm_num
  · exact le_of_mul_le_mul_right (by rw [mul_assoc,← sq,one_mul]; exact bound) hp

namespace Seed
variable (S : Seed V)

def rows (u : V) := univ.filter fun v => S.t v = S.t u

def load (e : S.Places) (u : V) (b : S.Index) : ℝ :=
  ∑ i ∈ univ.filter (fun i => S.slot (e i) = b),
    ((S.scale e (fun _ => false) i) * (e i (S.basic u)))^2

theorem load_independent (e f : S.Places) (u : V) (b : S.Index) :
    S.load e u b = S.load f u b := by
  let π := f.trans e.symm
  have hπ (i) : e (π i) = f i := e.apply_symm_apply _
  rw [load,load,sum_filter,sum_filter,← Equiv.sum_comp π]
  apply sum_congr rfl
  intro i _
  simp [scale,mass,hπ]

theorem row_load (e : S.Places) {E : Diagram V}
    (s : V → Bool) (hs : E.P.p = S.scale e s)
    (hr : ∀ u i, (E.code.point u i)^2 = (e i (S.basic u))^2)
    (u : V) (b : S.Index) : S.load e u b =
      ∑ i ∈ univ.filter (fun i => S.slot (e i) = b), (E.code.frame u i)^2 := by
  apply sum_congr rfl
  intro i _
  change _ = (E.P.p i * E.code.point u i)^2
  rw [mul_pow,mul_pow,hr,hs,scale,scale]
  split <;> simp

theorem capacity {E : Diagram V} (h : S.Makes E) (e : S.Places) (u : V) (b : S.Index) :
    ((S.rows u).card:ℝ) * S.load e u b ≤ 1 := by
  obtain ⟨_,_,_,_,f,s,hs,hx,hr⟩ := h
  rw [S.load_independent e f,S.row_load f s hs hr]
  refine block_mass _ E.code.orthogonal u _ _ fun v hv => ?_
  obtain ⟨w,hw,ha⟩ := S.row_sign f hx hr (mem_filter.mp hv).2 b
  exact ⟨w,hw,fun i hi => ha i (mem_filter.mp hi).2⟩

theorem total_load {E : Diagram V} (h : S.Makes E) (e : S.Places) (u : V) :
    ∑ b, S.load e u b = 1 := by
  obtain ⟨_,_,_,_,f,s,hs,_,hr⟩ := h
  simp_rw [S.load_independent e f,S.row_load f s hs hr]
  rw [sum_fiberwise]
  have he := congrArg (fun M : Matrix V V ℝ => M u u) (mul_eq_one_comm.mp E.code.orthogonal)
  simpa only [Matrix.mul_apply,transpose_apply,Matrix.one_apply,if_true,sq] using he

def active (e : S.Places) (u : V) := univ.filter fun b => S.load e u b ≠ 0

theorem room {E : Diagram V} (h : S.Makes E) (e : S.Places) (u : V) :
    (S.rows u).card ≤ (S.active e u).card := by
  have he : ∑ b ∈ S.active e u, S.load e u b = 1 := by
    rw [← S.total_load h e u]
    exact (sum_subset (filter_subset _ _) (fun b hb hn => by
      by_contra ht
      exact hn (mem_filter.mpr ⟨hb,ht⟩)))
  have ht := sum_le_sum (s := S.active e u) (fun b _ => S.capacity h e u b)
  rw [← mul_sum,he,mul_one,sum_const,nsmul_eq_mul,mul_one] at ht
  exact_mod_cast ht

theorem row_bound {E : Diagram V} (h : S.Makes E) (u : V) :
    (S.rows u).card ≤ S.size.val := by
  obtain ⟨e,_⟩ := h.2.2.2.2
  exact (S.room h e u).trans (by
    apply (card_filter_le _ _).trans
    simp [Index])

end Seed
end A57.Order
end
