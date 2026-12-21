import Witness.Complementary

/-!
# A second starting length for real complementary pairs

Check the nineteen aperiodic correlation coefficients of the two
ten-term sequences in the integers. A single identity then works for
all cyclic orders, even when two different lags coalesce.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness.Golay
open Matrix Finset
variable {d : ℕ} [NeZero d]

def tenA (i : Fin 10) : ℤ :=
  if i.val = 2 ∨ i.val = 4 ∨ i.val = 6 ∨ i.val = 7 then -1 else 1
def tenB (i : Fin 10) : ℤ :=
  if i.val = 2 ∨ i.val = 8 ∨ i.val = 9 then -1 else 1

def lag (i j : Fin 10) : Fin 19 := ⟨i.val+9-j.val, by omega⟩

def coeff (k : Fin 19) : ℤ :=
  ∑ i : Fin 10, ∑ j : Fin 10,
    if lag i j = k then tenA i * tenA j + tenB i * tenB j else 0

set_option maxHeartbeats 1200000 in
theorem ten_coeff : ∀ k, coeff k = if k.val = 9 then 20 else 0 := by
  decide +kernel

theorem transfer (f : Fin 19 → ℝ) :
    (∑ i : Fin 10, ∑ j : Fin 10,
      ((tenA i:ℝ) * tenA j + (tenB i:ℝ) * tenB j) * f (lag i j)) = 20 * f 9 := by
  have h : ∑ k, (coeff k:ℝ) * f k = 20 * f 9 := by
    have eq (k : Fin 19) : k.val = 9 ↔ k = 9 := by rw [Fin.ext_iff]; rfl
    simp [ten_coeff,eq,ite_mul]
  rw [← h]
  simp only [coeff,Int.cast_sum,Int.cast_ite,Int.cast_add,Int.cast_mul,Int.cast_zero,sum_mul]
  rw [sum_comm (s := univ) (t := univ) (f := fun k (i : Fin 10) =>
    ∑ j : Fin 10, (if lag i j = k then
      (tenA i:ℝ) * tenA j + (tenB i:ℝ) * tenB j else 0) * f k)]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [sum_comm]
  simp [ite_mul]

def row (d : ℕ) (v : Fin 10 → ℤ) (x : ZMod d) : ℝ :=
  ∑ i, if x = (i.val : ZMod d) then (v i:ℝ) else 0

theorem row_support (h : 10 ≤ d) (v : Fin 10 → ℤ) (hv : ∀ i, |v i| = 1) :
    supported 0 10 (row d v) := by
  intro x
  have eq (i : Fin 10) : x = (i.val : ZMod d) ↔ x.val = i.val := by
    constructor
    · rintro rfl
      exact ZMod.val_natCast_of_lt (by omega)
    · intro h
      rw [← h,ZMod.natCast_zmod_val]
  by_cases he : x.val < 10
  · let j : Fin 10 := ⟨x.val,he⟩
    have e (i : Fin 10) : x.val = i.val ↔ j = i := by rw [Fin.ext_iff]
    have hv' : |(v j:ℝ)| = 1 := by exact_mod_cast hv j
    simp [row,eq,e,hv',he]
  · have e (i : Fin 10) : x.val ≠ i.val := by omega
    simp [row,eq,e,he]

def sample (x y : ZMod d) (k : Fin 19) : ℝ :=
  if x-y = (k.val:ZMod d)-9 then 1 else 0

theorem gram_row (v : Fin 10 → ℤ) (x y : ZMod d) :
    gram (row d v) x y =
      ∑ i, ∑ j, (v i:ℝ) * v j * sample x y (lag i j) := by
  simp only [gram,mul_apply,transpose_apply,circulant_apply,row,sum_mul,mul_sum]
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have hv : ((lag i j).val:ZMod d)-9 = (i.val:ZMod d)-j.val := by
    rw [lag,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_ofNat]
    abel
  have he (z : ZMod d) : x-z = (i.val:ZMod d) ↔ z = x-i.val := by
    rw [sub_eq_iff_eq_add',eq_sub_iff_add_eq,eq_comm]
  have hf : y-(x-i.val) = (j.val:ZMod d) ↔ x-y = (i.val:ZMod d)-j.val := by
    rw [sub_sub_eq_add_sub,sub_eq_iff_eq_add,sub_eq_iff_eq_add]
    rw [add_comm _ x,← sub_eq_iff_eq_add,eq_comm]
    abel_nf
  simp only [sample,hv,he,ite_mul,zero_mul,sum_ite_eq',mem_univ,↓reduceIte,hf]
  split <;> simp

theorem ten (hd : 10 ≤ d) :
    ∃ u v : ZMod d → ℝ, supported 0 10 u ∧ supported 0 10 v ∧
      gram u + gram v = (20:ℝ) • (1 : Matrix (ZMod d) (ZMod d) ℝ) := by
  refine ⟨row d tenA,row d tenB,row_support hd _ (by decide +kernel),
    row_support hd _ (by decide +kernel),?_⟩
  ext x y
  rw [Matrix.add_apply,gram_row,gram_row]
  have e := transfer (sample x y)
  simp only [add_mul,sum_add_distrib] at e
  rw [e]
  simp [sample,one_apply,Matrix.smul_apply,sub_eq_zero]

end A57.Witness.Golay
end
