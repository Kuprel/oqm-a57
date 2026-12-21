import A57.Peak.Orthogonal

/-!
# An odd level must be a singleton
-/
set_option autoImplicit false
noncomputable section
namespace A57.Peak
open Finset Matrix
open scoped Classical

open A57.Order A57.Order.RootCode
variable {V : Type*} [Fintype V] [DecidableEq V] {C : RootCode V} {z : V → ℝ}
  (h : C.Keep z)

open SpectralMixing.Layers

theorem sum_rest (i u v : V) :
    proj C i u v + ∑ j ∈ rest C i, C.frame u j * C.frame v j = if u = v then 1 else 0 := by
  have he := congrArg (fun M : Matrix V V ℝ => M u v)
    (mul_eq_one_comm.mp C.orthogonal)
  simp only [Matrix.mul_apply,transpose_apply,Matrix.one_apply] at he
  rw [entry,rest,sum_filter,← sum_add_distrib,← he]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : C.block j = C.block i <;> simp [idempotent,hj]

theorem norm_rest {i : V} (hi : Hits h i) (u : V) :
    size h (index h u) * (∑ j ∈ rest C i, C.frame u j ^ 2) =
      (size h (index h u):ℝ) - 1 := by
  have he := sum_rest i u u (C := C)
  simp only [← sq,ite_true] at he
  linear_combination (size h (index h u):ℝ) * he - diag h hi u

theorem singleton {i : V} (hi : Hits h i) (t : Level h) (ho : ¬ Even (size h t)) :
    size h t = 1 := by
  have he := norm_rest h hi (pick h t)
  rw [picked] at he
  have hz : ∑ j ∈ rest C i, C.frame (pick h t) j ^ 2 = 0 := by
    refine sum_eq_zero fun j hj => ?_
    have hn := not_ne_iff.mp (mt (even_seen h hi hj t) ho)
    simp [point_mul,hn]
  rw [hz,mul_zero,eq_comm,sub_eq_zero] at he
  exact_mod_cast he

theorem absent {i : V} (hi : Hits h i) {t : Level h} (ht : size h t = 1)
    {j : V} (hj : j ∈ rest C i) : C.frame (pick h t) j = 0 := by
  have he := norm_rest h hi (pick h t)
  rw [picked,ht,Nat.cast_one,one_mul,sub_self] at he
  exact eq_zero_of_pow_eq_zero ((sum_eq_zero_iff_of_nonneg (fun j _ =>
    sq_nonneg (C.frame (pick h t) j))).mp he j hj)

theorem size_varies (hn : (allLevels h).card < Fintype.card V) :
    ∃ t : Level h, 1 < size h t := by
  by_contra! he
  have hh (t : Level h) : size h t = 1 := le_antisymm (he t) (pos h t)
  have hz := size_sum h
  simp only [hh,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,mul_one,
    Fintype.card_coe] at hz
  exact hn.ne hz

theorem more {i : V} (hi : Hits h i) (hn : (allLevels h).card < Fintype.card V) :
    (rest C i).Nonempty := by
  obtain ⟨t,ht⟩ := size_varies h hn
  have he := norm_rest h hi (pick h t)
  rw [picked] at he
  by_contra! hz
  rw [hz,sum_empty,mul_zero,eq_comm,sub_eq_zero] at he
  exact ht.ne' (by exact_mod_cast he)

end A57.Peak
end
