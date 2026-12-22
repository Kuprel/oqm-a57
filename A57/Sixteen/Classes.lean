import A57.Sixteen.Rows
import A57.Peak.Projection
import A57.Peak.Complement

/-!
# All columns of full degree

Suppose every column reaches the degree bound. Each family of
conjugate columns then gives one sign vector on every class. The
number of families equals every class size, and the sign vectors on a
class are mutually orthogonal. A class with more than two vertices has
a multiple of four of them.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Peak
open Finset Matrix
open scoped Classical

open A57.Order A57.Order.RootCode
variable {V : Type*} [Fintype V] [DecidableEq V] {C : RootCode V} {z : V → ℝ}
  (h : C.Keep z)

/-- The families of conjugate columns. -/
def orbits (C : RootCode V) : Finset C.Blocks := univ.image C.block

theorem fiber (i u v : V) :
    proj C i u v =
      ∑ j ∈ univ.filter (fun j => C.block j = C.block i), C.frame u j * C.frame v j := by
  rw [entry,sum_filter]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : C.block j = C.block i <;> simp [idempotent,hj]

theorem resolution (u v : V) :
    ∑ b ∈ orbits C, proj C b.out u v = if u = v then 1 else 0 := by
  have he := congrArg (fun M : Matrix V V ℝ => M u v) (mul_eq_one_comm.mp C.orthogonal)
  simp only [Matrix.mul_apply,transpose_apply,Matrix.one_apply] at he
  have hf : ∑ b ∈ orbits C, ∑ j ∈ univ.filter (fun j => C.block j = b),
      C.frame u j * C.frame v j = ∑ j, C.frame u j * C.frame v j :=
    sum_fiberwise_of_maps_to (fun j _ => mem_image_of_mem _ (mem_univ j)) _
  rw [← he,← hf]
  refine sum_congr rfl fun b _ => ?_
  rw [fiber,C.block_out]

variable (ha : ∀ i, Hits h i)
include ha

theorem size_eq (u : V) : size h (index h u) = (orbits C).card := by
  have hk := resolution (C := C) u u
  rw [if_pos rfl] at hk
  have hm : ∑ b ∈ orbits C, (size h (index h u) : ℝ) * proj C b.out u u =
      (orbits C).card := by
    rw [sum_congr rfl fun b _ => diag h (ha b.out) u,sum_const,nsmul_eq_mul,mul_one]
  rw [← Finset.mul_sum,hk,mul_one] at hm
  exact_mod_cast hm

theorem level_size (t : Level h) : size h t = (orbits C).card := by
  have e := size_eq h ha (pick h t)
  rwa [picked] at e

theorem sign_rows {u v : V} (hl : index h v = index h u) :
    ∑ b ∈ orbits C, sign h b.out u * sign h b.out v =
      if u = v then ((orbits C).card : ℤ) else 0 := by
  have hf : ∀ b ∈ orbits C, ((sign h b.out u * sign h b.out v : ℤ) : ℝ) =
      size h (index h v) * proj C b.out u v := by
    intro b _
    rw [formula h (ha b.out) u v,if_pos hl,Int.cast_mul]
  have hr : ((∑ b ∈ orbits C, sign h b.out u * sign h b.out v : ℤ) : ℝ) =
      ((orbits C).card : ℝ) * (if u = v then 1 else 0) := by
    rw [Int.cast_sum,sum_congr rfl hf,← Finset.mul_sum,resolution,size_eq h ha v]
  by_cases e : u = v
  · rw [if_pos e] at hr ⊢
    rw [mul_one] at hr
    exact_mod_cast hr
  · rw [if_neg e] at hr ⊢
    rw [mul_zero] at hr
    exact_mod_cast hr

theorem four_dvd (h3 : 2 < (orbits C).card) : 4 ∣ (orbits C).card := by
  obtain ⟨b,hb⟩ := card_pos.mp (Nat.zero_lt_of_lt h3)
  obtain ⟨i,_,_⟩ := mem_image.mp hb
  have hs := size_eq h ha i
  rw [← hs] at h3
  obtain ⟨u,v,w,hu,hv,hx,huv,huw,hvw⟩ := two_lt_card_iff.mp h3
  rw [member h] at hu hv hx
  have b1 := sign_rows h ha (u := u) (v := u) rfl
  have b2 := sign_rows h ha (u := u) (v := v) (hv.trans hu.symm)
  have b3 := sign_rows h ha (u := u) (v := w) (hx.trans hu.symm)
  have b4 := sign_rows h ha (u := v) (v := w) (hx.trans hv.symm)
  rw [if_pos rfl] at b1
  rw [if_neg huv] at b2
  rw [if_neg huw] at b3
  rw [if_neg hvw] at b4
  exact four_dvd_of_sign_rows (orbits C) (fun b => sign h b.out u) (fun b => sign h b.out v)
    (fun b => sign h b.out w) (fun b => plus_minus h b.out u) (fun b => plus_minus h b.out v)
    (fun b => plus_minus h b.out w) b1 b2 b3 b4

/-- With every column of full degree the classes are equally large.
Their common size is at most two or a multiple of four. -/
theorem equal_classes :
    (∀ t : Level h, size h t = (orbits C).card) ∧
    ((orbits C).card ≤ 2 ∨ 4 ∣ (orbits C).card) ∧
    Fintype.card V = (allLevels h).card * (orbits C).card := by
  refine ⟨level_size h ha,?_,?_⟩
  · rcases Nat.lt_or_ge 2 (orbits C).card with h3|h3
    · exact Or.inr (four_dvd h ha h3)
    · exact Or.inl h3
  · rw [← size_sum h,sum_congr rfl fun t _ => level_size h ha t,sum_const,card_univ,
      Fintype.card_coe,smul_eq_mul]

end A57.Peak
end
