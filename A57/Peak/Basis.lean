import A57.Peak.Levels

/-!
# When the field degree reaches the number of states
-/
set_option autoImplicit false
noncomputable section
namespace A57.Peak
open Finset Matrix
open scoped Classical

open A57.Order A57.Order.RootCode
variable {V : Type*} [Fintype V] [DecidableEq V] {C : RootCode V} {z : V → ℝ}
  (h : C.Keep z)

open Module Submodule

def Hits (i : V) : Prop := finrank ℚ (field h i) = (allLevels h).card

def value (i : V) (t : Level h) := root h i (pick h t)

theorem spans (i : V) : ⊤ ≤ span ℚ (Set.range (value h i)) := by
  intro x _
  obtain ⟨a,ha⟩ := (span_field h i x.val).mp x.property
  have he : x = ∑ u, (a u * (sign h i u : ℚ)) • value h i (index h u) := by
    apply Subtype.ext
    rw [IntermediateField.coe_sum,ha]
    apply sum_congr rfl
    intro u _
    rw [signed h i u]
    simp [value,Rat.smul_def,root_val,mul_assoc]
  rw [he]
  exact sum_mem fun u _ => smul_mem _ _ (subset_span (Set.mem_range_self _))

theorem basis {i : V} (hi : Hits h i) : LinearIndependent ℚ (value h i) := by
  let _ := finite_field h i
  exact linearIndependent_of_top_le_span_of_card_eq_finrank (spans h i)
    ((Fintype.card_coe _).trans hi.symm)

theorem compare {i : V} (hi : Hits h i) (a : Level h)
    (f : Level h → ℚ) (hf : ∑ t, (f t : ℝ) * C.point (pick h t) i =
      C.point (pick h a) i) (t : Level h) : f t = if t = a then 1 else 0 := by
  have he : ∑ l, f l • value h i l = value h i a := by
    apply Subtype.ext
    rw [IntermediateField.coe_sum]
    rw [← show (value h i a).val = C.point (pick h a) i from rfl] at hf
    exact Eq.trans (sum_congr rfl fun t _ => by simp [Rat.smul_def,value,root_val]) hf
  apply sub_eq_zero.mp
  apply (Fintype.linearIndependent_iff.mp (basis h hi)
    (fun l => f l - if l = a then 1 else 0) _ t)
  simp only [sub_smul,sum_sub_distrib,he,ite_smul,one_smul,zero_smul,
    sum_ite_eq',mem_univ,if_true,sub_self]

theorem visible {i : V} (hi : Hits h i) (u : V) : C.point u i ≠ 0 := by
  have ht := (basis h hi).ne_zero (index h u)
  have hn : C.point (pick h (index h u)) i ≠ 0 := fun hh => ht (Subtype.ext hh)
  rw [signed h i u]
  exact mul_ne_zero (by rcases plus_minus h i u with he|he <;> simp [he]) hn

end A57.Peak
end
