import math.SpectralMixing
import Mathlib.Tactic.FieldSimp

/-!
# Bases adapted to rank-two average mixing

Orthogonal rotations within an eigenspace preserve its projector. In a
rank-two system one can choose the columns for each repeated eigenvalue
with disjoint supports. This works for arbitrary finite real symmetric
matrices, and does not require simple spectrum or connectedness.
-/

set_option autoImplicit false
noncomputable section
namespace SpectralMixing.Modes
open Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}

/-- Evaluate a polynomial spectral multiplier in the original coordinates. -/
theorem eval_entry (D : Modes A) (p : Polynomial ℝ) (u v : V) :
    (∑ k ∈ range (p.natDegree + 1), p.coeff k * (A ^ k) u v) =
      ∑ i, D.Q u i * p.eval (D.energy i) * D.Q v i := by
  simp only [D.power_entry, Polynomial.eval_eq_sum_range, Finset.mul_sum, Finset.sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- A common interpolation set permits comparison of two diagonalizations. -/
theorem proj_as_poly (D : Modes A) (E : Finset ℝ) (h : ∀ i, D.energy i ∈ E)
    (r : ℝ) (u v : V) :
    D.proj r u v =
      let p := Lagrange.interpolate E id (fun t => if t = r then (1 : ℝ) else 0)
      ∑ k ∈ range (p.natDegree + 1), p.coeff k * (A ^ k) u v := by
  dsimp only
  rw [D.eval_entry, proj, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  have e := Lagrange.eval_interpolate_at_node (fun t => if t = r then (1 : ℝ) else 0)
    (Set.injOn_id _) (show D.energy i ∈ E from h i)
  rw [id_eq] at e
  rw [e]
  split <;> simp

theorem proj_independent (D F : Modes A) (r : ℝ) (u v : V) :
    D.proj r u v = F.proj r u v := by
  let E := univ.image D.energy ∪ univ.image F.energy
  rw [D.proj_as_poly E (fun i => mem_union_left _ (mem_image_of_mem _ (mem_univ i))),
      F.proj_as_poly E (fun i => mem_union_right _ (mem_image_of_mem _ (mem_univ i)))]

theorem mixing_extend (D : Modes A) (E : Finset ℝ) (h : univ.image D.energy ⊆ E)
    (u v : V) : D.mixing u v = ∑ r ∈ E, D.proj r u v ^ 2 := by
  refine sum_subset h fun r _ hr => ?_
  have hn (i : V) : D.energy i ≠ r := fun e =>
    hr (mem_image.mpr ⟨i,mem_univ _,e⟩)
  simp [proj, hn]

/-- The projector definition is independent of the chosen orthogonal basis. -/
theorem mixing_independent (D F : Modes A) : D.mixing = F.mixing := by
  let E := univ.image D.energy ∪ univ.image F.energy
  ext u v
  rw [D.mixing_extend E subset_union_left, F.mixing_extend E subset_union_right]
  exact sum_congr rfl fun r _ => by rw [D.proj_independent F]

/-- A split basis never has two columns of equal energy nonzero at one row. -/
def Split (D : Modes A) : Prop :=
  ∀ i j, i ≠ j → D.energy i = D.energy j → ∀ u, D.Q u i * D.Q u j = 0

private def rotate (Q : Matrix V V ℝ) (i j : V) (c s : ℝ) : Matrix V V ℝ :=
  .of fun v k =>
    if k = i then c * Q v i - s * Q v j else
    if k = j then s * Q v i + c * Q v j else Q v k

private theorem rotate_sum (Q : Matrix V V ℝ) (i j : V) (hij : i ≠ j)
    (c s : ℝ) (hcs : c^2 + s^2 = 1) (f : V → ℝ) (hf : f i = f j) (u v : V) :
    (∑ k, rotate Q i j c s u k * f k * rotate Q i j c s v k) =
      ∑ k, Q u k * f k * Q v k := by
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨Ne.symm hij,mem_univ _⟩
  rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ _ (mem_univ i),
    ← sum_erase_add _ _ hj, ← sum_erase_add _ _ hj, add_assoc, add_assoc]
  apply congrArg₂ (· + ·)
  · refine sum_congr rfl fun k hk => ?_
    have hki := (mem_erase.mp (mem_erase.mp hk).2).1
    have hkj := (mem_erase.mp hk).1
    simp [rotate, hki, hkj]
  · simp only [rotate, of_apply, if_neg (Ne.symm hij), ↓reduceIte, hf]
    linear_combination (Q u i * f j * Q v i + Q u j * f j * Q v j) * hcs

private def turn (D : Modes A) (i j : V) (hij : i ≠ j) (he : D.energy i = D.energy j)
    (c s : ℝ) (hcs : c^2+s^2=1) : Modes A := by
  let R := rotate D.Q i j c s
  have hrows : R * Rᵀ = 1 := by
    rw [← D.rows]
    ext u v
    simpa only [Matrix.mul_apply, transpose_apply, R, mul_one] using
      rotate_sum D.Q i j hij c s hcs (fun _ => 1) rfl u v
  refine ⟨D.energy, R, mul_eq_one_comm.mp hrows, hrows, ?_⟩
  exact D.decomp.trans (by
    ext u v
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, transpose_apply]
    exact (rotate_sum D.Q i j hij c s hcs D.energy he u v).symm)

private def rowSupport (D : Modes A) (a : V) : Finset V :=
  univ.filter fun i => D.Q a i ≠ 0

private theorem reduce (D : Modes A) (a i j : V) (hij : i ≠ j)
    (he : D.energy i = D.energy j) (hi : D.Q a i ≠ 0) (hj : D.Q a j ≠ 0) :
    ∃ F : Modes A, (F.rowSupport a).card < (D.rowSupport a).card := by
  let r := Real.sqrt (D.Q a i ^ 2 + D.Q a j ^ 2)
  have hpos : 0 < D.Q a i ^ 2 + D.Q a j ^ 2 :=
    add_pos (sq_pos_of_ne_zero hi) (sq_pos_of_ne_zero hj)
  have hr : r ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hcs : (D.Q a j / r)^2 + (D.Q a i / r)^2 = 1 := by
    rw [div_pow, div_pow, ← add_div, add_comm (D.Q a j ^ 2)]
    exact (div_eq_iff (pow_ne_zero 2 hr)).mpr (by rw [one_mul, show r^2 = _ from Real.sq_sqrt hpos.le])
  let F := D.turn i j hij he _ _ hcs
  have hzero : F.Q a i = 0 := by
    simp [F, turn, rotate]
    ring
  refine ⟨F, card_lt_card ⟨?_, ?_⟩⟩
  · intro k hk
    have hn := (mem_filter.mp hk).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    by_cases hki : k = i
    · rwa [hki]
    by_cases hkj : k = j
    · rwa [hkj]
    simpa [F, turn, rotate, hki, hkj] using hn
  · intro h
    exact (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ _,hi⟩))).2 hzero

/-- At rank two, orthogonality propagates a zero product from one vertex to all. -/
theorem cross_zero [Nonempty V] (D : Modes A) (hr : D.mixing.rank = 2)
    (a i j : V) (hij : i ≠ j) (he : D.energy i = D.energy j)
    (ha : D.Q a i * D.Q a j = 0) : ∀ v, D.Q v i * D.Q v j = 0 := by
  have hrep : ¬ Function.Injective D.energy := fun hinj => hij (hinj he)
  obtain ⟨b,c,_,hbc⟩ := (D.repeated_iff hrep).mp hr
  let f := fun v => D.Q v i * D.Q v j
  have ht (v : V) : f v = f b ∨ f v = f c :=
    (hbc v).imp (fun h => (D.feature_eq_iff v b).mp h i j he)
      (fun h => (D.feature_eq_iff v c).mp h i j he)
  have one : ∃ t : ℝ, ∀ v, f v = 0 ∨ f v = t := by
    rcases ht a with h|h
    · exact ⟨f c, fun v => (ht v).imp_left fun hv => hv.trans (h.symm.trans ha)⟩
    · exact ⟨f b, fun v => ((ht v).imp_right fun hv => hv.trans (h.symm.trans ha)).symm⟩
  obtain ⟨t,ht'⟩ := one
  have hsum : ∑ v, f v = 0 := D.cross hij
  rcases le_total 0 t with h|h
  · have hp (v : V) (_ : v ∈ (univ : Finset V)) : 0 ≤ f v := by
      rcases ht' v with e|e
      · exact le_of_eq e.symm
      · exact e.symm ▸ h
    exact fun v => (sum_eq_zero_iff_of_nonneg hp).mp hsum v (mem_univ _)
  · have hn (v : V) (_ : v ∈ (univ : Finset V)) : f v ≤ 0 := by
      rcases ht' v with e|e
      · exact le_of_eq e
      · exact e.symm ▸ h
    exact fun v => (sum_eq_zero_iff_of_nonpos hn).mp hsum v (mem_univ _)

/-- Split all repeated eigenspaces at once by minimizing support at one row. -/
theorem exists_split [Nonempty V] (D : Modes A) (hr : D.mixing.rank = 2) :
    ∃ F : Modes A, F.Split ∧ F.mixing.rank = 2 := by
  classical
  let a := Classical.arbitrary V
  have hex : ∃ n : ℕ, ∃ F : Modes A, (F.rowSupport a).card = n := ⟨_, D, rfl⟩
  obtain ⟨F, hF⟩ := Nat.find_spec hex
  have hf : F.mixing.rank = 2 := by rw [F.mixing_independent D, hr]
  refine ⟨F, ?_, hf⟩
  intro i j hij he
  apply F.cross_zero hf a i j hij he
  by_contra h
  obtain ⟨hi,hj⟩ := mul_ne_zero_iff.mp h
  obtain ⟨G,hG⟩ := F.reduce a i j hij he hi hj
  rw [hF] at hG
  exact (Nat.find_min hex hG) ⟨G,rfl⟩

end SpectralMixing.Modes
end
