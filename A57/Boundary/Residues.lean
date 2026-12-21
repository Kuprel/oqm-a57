import A57.Boundary.Probes

/-!
# The finite group and the finite pool

The two lists of probe coordinates take integer values on the dual.
The unit ball has bounded coordinates. Representatives of all residue
classes are also bounded, by rounding a real spanning expression.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Boundary.Data
open Matrix Finset A57.Order
open scoped Classical
variable {V : Type*} [Fintype V] (D : Data V)

def box (B : Probe V → ℝ) : Set (V → ℝ) :=
  {x | x ∈ D.dual ∧ ∀ i, |D.sample x i| ≤ B i}

theorem finite_box (B : Probe V → ℝ) : (D.box B).Finite := by
  let S := fun i => (Icc (-⌈B i⌉) ⌈B i⌉).image (fun k : ℤ => (k:ℝ))
  have hm (x : D.box B) (i : Probe V) : D.sample x.val i ∈ S i := by
    obtain ⟨k,hk⟩ := D.integral_sample x.property.1 i
    refine mem_image.mpr ⟨k,mem_Icc.mpr ?_,hk.symm⟩
    have h := abs_le.mp ((x.property.2 i).trans (Int.le_ceil (B i)))
    rw [hk] at h
    exact_mod_cast h
  let enc : ↥(D.box B) → ∀ i, ↥(S i) := fun x i => ⟨_,hm x i⟩
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective enc
  intro x y h
  exact Subtype.ext (D.separates (funext fun i => congrArg Subtype.val (congrFun h i)))

theorem finite_candidates : {x | x ∈ D.dual ∧ D.Candidate x}.Finite := by
  apply (D.finite_box (fun i => ∑ k, |D.probe i k|)).subset
  rintro x ⟨hx,hc⟩
  have h (k : V) : |x k| ≤ 1 := by
    have e : (x k)^2 ≤ 1 := by
      rw [← hc.1,sq]
      exact single_le_sum (f := fun l => x l * x l)
        (fun _ _ => mul_self_nonneg _) (mem_univ k)
    exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  refine ⟨hx,fun i => ?_⟩
  unfold sample dotProduct
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (h k)

def pool : Finset (V → ℝ) := D.finite_candidates.toFinset

theorem mem_pool (x : V → ℝ) : x ∈ D.pool ↔ x ∈ D.dual ∧ D.Candidate x :=
  Set.Finite.mem_toFinset _

/-- For integral walk data this is the walk lattice inside its dual. -/
def base : AddSubgroup D.dual := D.walks.comap D.dual.subtype

abbrev Group := D.dual ⧸ D.base

def reduce : D.dual →+ D.Group := QuotientAddGroup.mk' D.base

theorem reduce_zero (x : D.dual) : D.reduce x = 0 ↔ x.val ∈ D.walks := by
  rw [reduce,QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff]
  rfl

def radius (i : Probe V) : ℝ := ∑ t, |D.probe i ⬝ᵥ D.probe t|

theorem representative (h : D.walks ≤ D.dual) (x : D.dual) :
    ∃ y : D.box D.radius, D.reduce ⟨y.val,y.property.1⟩ = D.reduce x := by
  obtain ⟨c,hc⟩ := D.spanning x.val
  let w := ∑ t, ⌊c t⌋ • D.probe t
  have hw : w ∈ D.walks := D.walks.sum_mem fun t _ =>
    D.walks.zsmul_mem (D.probe_mem _) _
  let y := x.val - w
  have hy : y ∈ D.dual := D.dual.sub_mem x.property (h hw)
  have e : y = ∑ t, Int.fract (c t) • D.probe t := by
    unfold y w
    rw [← hc,← sum_sub_distrib]
    exact sum_congr rfl fun t _ => by
      rw [← Int.self_sub_floor,sub_smul,Int.cast_smul_eq_zsmul]
  have hb (i : Probe V) : |D.sample y i| ≤ D.radius i := by
    rw [e,sample,dotProduct_sum,radius]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => ?_)
    rw [dotProduct_smul,smul_eq_mul,abs_mul,abs_of_nonneg (Int.fract_nonneg _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one _).le
  refine ⟨⟨y,hy,hb⟩,?_⟩
  have eq : (⟨y,hy⟩ : D.dual) = x - ⟨w,h hw⟩ := rfl
  change D.reduce ⟨y,hy⟩ = _
  rw [eq,map_sub,(D.reduce_zero ⟨w,h hw⟩).mpr hw,sub_zero]

theorem group_finite (h : D.walks ≤ D.dual) : Finite D.Group := by
  let _ := Set.finite_coe_iff.mpr (D.finite_box D.radius)
  let f : ↥(D.box D.radius) → D.Group := fun y => D.reduce ⟨y.val,y.property.1⟩
  refine Finite.of_surjective f fun g => ?_
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective D.base g
  exact D.representative h x

end A57.Boundary.Data
end
