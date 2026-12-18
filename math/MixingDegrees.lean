import math.MixingClasses

/-!
# Degree is a coordinate on the line of average states

The rank-two formula for a nonregular graph follows directly from
the normalization of the average and the diagonal of the second power.
-/

set_option autoImplicit false
noncomputable section
namespace SpectralMixing
open Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The degree vector with its mean subtracted. -/
def centeredDegree (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℝ :=
  (G.degree v : ℝ) - (∑ u, (G.degree u : ℝ)) / (Fintype.card V : ℝ)

namespace Modes
variable (D : Modes A)

theorem mixing_symmetric (u v : V) : D.mixing u v = D.mixing v u := by
  rw [D.gram,Matrix.mul_apply,Matrix.mul_apply]
  exact sum_congr rfl fun k _ => mul_comm _ _

theorem mass_column (i j : V) :
    ∑ u, D.feature u (i,j) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    simp [feature,D.norm_sq]
  · by_cases he : D.energy i = D.energy j
    · simp [feature,he,D.cross h,h]
    · simp [feature,he,h]

theorem sum_mixing (v : V) : ∑ u, D.mixing u v = 1 := by
  rw [D.gram]
  simp only [Matrix.mul_apply,transpose_apply]
  rw [sum_comm,Fintype.sum_prod_type]
  simp only [← sum_mul,D.mass_column,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,↓reduceIte]
  exact D.mass_one v

theorem separation {a b : V} (hne : D.feature.row a ≠ D.feature.row b) :
    0 < D.mixing b b - D.mixing a b - D.mixing b a + D.mixing a a := by
  have h : ∃ k, D.feature a k ≠ D.feature b k :=
    not_forall.mp fun hh => hne (funext hh)
  obtain ⟨k,hk⟩ := h
  have hp : 0 < ∑ l, (D.feature a l - D.feature b l)^2 :=
    sum_pos' (fun _ _ => sq_nonneg _) ⟨k,mem_univ _,sq_pos_of_ne_zero (sub_ne_zero.mpr hk)⟩
  convert hp using 1
  rw [D.gram]
  simp only [Matrix.mul_apply,transpose_apply,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

variable (F : Modes (G.adjMatrix ℝ))

theorem degree_entry (u : V) :
    (G.degree u : ℝ) = ∑ i, F.energy i ^ 2 * F.feature u (i,i) := by
  rw [← G.adjMatrix_mul_self_apply_self (α := ℝ) u,← sq,F.power_entry]
  refine sum_congr rfl fun i _ => ?_
  rw [F.diag_entry]
  ring

theorem degree_affine {u a b : V} {t : ℝ}
    (h : ∀ ij, F.feature u ij = (1-t)*F.feature a ij + t*F.feature b ij) :
    (G.degree u : ℝ) = (1-t)*G.degree a + t*G.degree b := by
  rw [F.degree_entry,F.degree_entry,F.degree_entry,Finset.mul_sum,Finset.mul_sum,
    ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [h]; ring

theorem degree_distinct {a b : V} (hne : G.degree a ≠ G.degree b) :
    F.feature.row a ≠ F.feature.row b := by
  intro h
  apply hne
  have he (i : V × V) : F.feature a i = F.feature b i := congrFun h i
  exact_mod_cast (show (G.degree a : ℝ) = G.degree b by
    rw [F.degree_entry,F.degree_entry]
    exact sum_congr rfl fun i _ => by rw [he])

theorem degree_line {a b : V} (hne : G.degree a ≠ G.degree b)
    (hr : F.mixing.rank = 2) (u : V) :
    ∃ t : ℝ, (G.degree u : ℝ) = (1-t)*G.degree a + t*G.degree b ∧
      ∀ ij, F.feature u ij = (1-t)*F.feature a ij + t*F.feature b ij := by
  obtain ⟨t,h⟩ := line_through F.feature (mass V) F.mass_one
    (F.mixing_rank.symm.trans hr) (F.degree_distinct hne) u
  exact ⟨t,F.degree_affine h,h⟩

theorem mixing_affine {a b : V} (hne : G.degree a ≠ G.degree b)
    (hr : F.mixing.rank = 2) (u v : V) :
    F.mixing u v = F.mixing a v + ((G.degree u : ℝ) - G.degree a) *
      ((F.mixing b v - F.mixing a v) / ((G.degree b : ℝ) - G.degree a)) := by
  have hba : (G.degree b : ℝ) - G.degree a ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast hne.symm)
  obtain ⟨t,ht,h⟩ := F.degree_line hne hr u
  have eq : F.mixing u v = (1-t)*F.mixing a v + t*F.mixing b v := by
    rw [F.gram,Matrix.mul_apply,Matrix.mul_apply,Matrix.mul_apply,mul_sum,mul_sum,
      ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [h]; ring
  rw [ht,eq]
  field_simp
  ring

theorem degree_formula [Nonempty V] {a b : V} (hne : G.degree a ≠ G.degree b)
    (hr : F.mixing.rank = 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ u v, F.mixing u v =
      1 / (Fintype.card V : ℝ) + c * centeredDegree G u * centeredDegree G v := by
  let n := (Fintype.card V : ℝ)
  have hn : n ≠ 0 := (Nat.cast_pos.mpr (Fintype.card_pos (α := V))).ne'
  let d := (G.degree b : ℝ) - G.degree a
  have hd : d ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne.symm)
  let f := fun v => (F.mixing b v - F.mixing a v) / d
  have h (u v) : F.mixing u v =
      F.mixing a v + ((G.degree u : ℝ) - G.degree a) * f v :=
    F.mixing_affine hne hr u v
  have center (u v) : F.mixing u v = 1/n + centeredDegree G u * f v := by
    have hsum := F.sum_mixing v
    rw [sum_congr rfl (fun w _ => h w v),sum_add_distrib,← sum_mul,sum_sub_distrib,
      sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul] at hsum
    rw [h u v,centeredDegree]
    dsimp only [n] at hn ⊢
    field_simp
    linear_combination hsum
  let k := (F.mixing b b - F.mixing a b - F.mixing b a + F.mixing a a)
  have hk : 0 < k := F.separation (F.degree_distinct hne)
  refine ⟨k/d^2, div_pos hk (sq_pos_of_ne_zero hd), fun u v => ?_⟩
  have ff : f v = centeredDegree G v * (k/d^2) := by
    calc
      f v = (F.mixing v b - F.mixing v a) / d := by
        rw [F.mixing_symmetric v b,F.mixing_symmetric v a]
      _ = _ := by
        rw [center v b,center v a]
        dsimp only [k,f]
        field_simp
        ring
  rw [center u v,ff]
  dsimp only [n]
  ring

end Modes
end SpectralMixing
end
