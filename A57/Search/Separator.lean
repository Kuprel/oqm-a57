import A57.Search.Rounding

/-!
# A small integral matrix with simple spectrum for each family

At every tie shift just the column visible at the first endpoint. The
shift is 3n times the number of nonzero entries in that column. Each
projector after this scaling is integral. The shift is zero on the
remaining columns, so the full spectrum is separated with one choice.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Order.RootCode
open Finset Matrix SpectralMixing.Layers
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
  {C : RootCode V} {z : V → ℝ} {i : V}

def move (C : RootCode V) (z : V → ℝ) (i : V) : Prop :=
  C.point C.a i ≠ 0 ∧ ∃ j, i ≠ j ∧ z i = z j

def slope (C : RootCode V) (z : V → ℝ) (i : V) : ℕ :=
  if C.move z i then (univ.filter fun u => C.point u i ≠ 0).card else 0

def shifted (C : RootCode V) (z : V → ℝ) (i : V) : ℝ :=
  z i + 3 * (Fintype.card V:ℝ) * (C.slope z i:ℝ)

theorem level_edge (hz : C.Keep z) (hi : C.move z i) (u : V) :
    C.point u i = 0 ∨ C.point u i = 1 ∨ C.point u i = -1 := by
  obtain ⟨ha,j,hn,he⟩ := hi
  have hl := (C.pivot i).resolve_right fun h => ha h.1
  have hj := (mul_eq_zero.mp (hz.2 _ _ hn he C.a)).resolve_left ha
  have ht := ((C.pivot j).resolve_left (by rw [hj]; exact zero_ne_one)).2
  have hr := (mul_eq_zero.mp (hz.2 _ _ hn he C.b)).resolve_right (by rw [ht]; exact one_ne_zero)
  obtain ⟨t,h0,h1,hu⟩ := C.interpolate u
  have e := hu i
  rw [hl,hr] at e
  have edge : t = 0 ∨ t = 1 := by
    by_contra! ht
    have h : C.Interior := ⟨u,t,lt_of_le_of_ne h0 (Ne.symm ht.1),
      lt_of_le_of_ne h1 ht.2,hu⟩
    exact hn (h.simple hz he)
  rcases edge with rfl|rfl
  · right
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    simpa using e
  · left
    simpa using e

omit [DecidableEq V] in
theorem slope_pos (hi : C.move z i) : 0 < C.slope z i := by
  rw [slope,if_pos hi]
  exact card_pos.mpr ⟨C.a,mem_filter.mpr ⟨mem_univ _,hi.1⟩⟩

omit [DecidableEq V] in
theorem slope_le (C : RootCode V) (z : V → ℝ) (i : V) :
    C.slope z i ≤ Fintype.card V := by
  unfold slope
  split
  · exact card_le_univ _
  · exact Nat.zero_le _

theorem slope_scale (hz : C.Keep z) (hi : C.move z i) :
    (C.p i * C.p i) * (C.slope z i:ℝ) = 1 := by
  have he := congrFun C.weight_identity i
  simp only [Finset.sum_apply,Pi.mul_apply,Pi.one_apply] at he
  rw [← he, slope,if_pos hi,card_filter,Nat.cast_sum]
  congr 1
  exact sum_congr rfl fun u _ => by
    rcases level_edge hz hi u with h|h|h <;> simp [h]

theorem slope_whole (hz : C.Keep z) (i u v : V) :
    whole (C.frame u i * (3 * (Fintype.card V:ℝ) * (C.slope z i:ℝ)) * C.frame v i) := by
  by_cases hi : C.move z i
  · have he : C.frame u i * (3 * (Fintype.card V:ℝ) * (C.slope z i:ℝ)) * C.frame v i =
        3 * (Fintype.card V:ℝ) * C.point u i * C.point v i := by
      simp only [frame,of_apply]
      linear_combination 3 * (Fintype.card V:ℝ) * C.point u i * C.point v i * slope_scale hz hi
    rw [he]
    have hl : ∀ x, whole (C.point x i) := by
      intro x
      rcases level_edge hz hi x with h|h|h
      · exact ⟨0,by simpa using h⟩
      · exact ⟨1,by simpa using h⟩
      · exact ⟨-1,by simpa using h⟩
    obtain ⟨a,ha⟩ := hl u
    obtain ⟨b,hb⟩ := hl v
    exact ⟨3*(Fintype.card V:ℤ)*a*b,by simp [ha,hb]⟩
  · exact ⟨0,by simp [slope,hi]⟩

theorem shifted_whole (hz : C.Keep z) (u v : V) :
    whole (form C.frame (C.shifted z) u v) := by
  have hm : C.multiplier z := hz.1.nearest.1
  have h0 := ((C.multiplier_iff z).mp hm).2 u v
  let w (i : V) := 3*(Fintype.card V:ℝ)*(C.slope z i:ℝ)
  change whole (form C.frame (z + w) u v)
  rw [map_add,Matrix.add_apply]
  apply whole_add h0
  rw [entry]
  choose f hf using fun i => slope_whole hz i u v
  exact ⟨∑ i, f i, by rw [Int.cast_sum]; exact sum_congr rfl fun i _ => hf i⟩

theorem small_energy (hz : C.Keep z) (i : V) : |z i| ≤ (Fintype.card V:ℝ) := by
  have he := (Search.entry_sq z i).trans (C.limit_nearest hz.1.nearest)
  unfold limit at he
  nlinarith [sq_abs (z i),Nat.cast_nonneg (α := ℝ) (Fintype.card V)]

theorem shifted_bound (hz : C.Keep z) (hn : 2 ≤ Fintype.card V) (i : V) :
    |C.shifted z i| ≤ (Fintype.card V:ℝ)^3 := by
  have hlt : C.slope z i < Fintype.card V := by
    rw [slope]
    split
    · rename_i hi
      obtain ⟨ha,j,hne,he⟩ := hi
      have hj := (mul_eq_zero.mp (hz.2 _ _ hne he C.a)).resolve_left ha
      have ht := ((C.pivot j).resolve_left (by rw [hj]; exact zero_ne_one)).2
      have hr := (mul_eq_zero.mp (hz.2 _ _ hne he C.b)).resolve_right (by rw [ht]; exact one_ne_zero)
      rw [← card_univ]
      exact card_lt_card ⟨filter_subset _ _,fun h =>
        (mem_filter.mp (h (mem_univ C.b))).2 hr⟩
    · omega
  have h1 : (C.slope z i:ℝ) + 1 ≤ (Fintype.card V:ℝ) := by exact_mod_cast hlt
  have h2 := Search.order_real hn
  apply (abs_add_le _ _).trans
  rw [abs_of_nonneg (by positivity : 0 ≤ 3*(Fintype.card V:ℝ)*(C.slope z i:ℝ))]
  let n : ℝ := Fintype.card V
  have h3 : 0 ≤ n*(n-1)*(n-2) := mul_nonneg
    (mul_nonneg (by unfold n; positivity) (by unfold n; linarith)) (by unfold n; linarith)
  unfold n at h3
  linarith [small_energy hz i,mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) (Fintype.card V))]

theorem slope_unique (hz : C.Keep z) (i j : V) (he : z i = z j)
    (hs : C.slope z i = C.slope z j) : i = j := by
  by_contra hn
  have h1 := hz.2 _ _ hn he C.a
  by_cases hi : C.point C.a i = 0
  · have h2 := ((C.pivot i).resolve_left (by rw [hi]; exact zero_ne_one)).2
    have h3 : C.point C.a j ≠ 0 := by
      intro hj
      have h4 := ((C.pivot j).resolve_left (by rw [hj]; exact zero_ne_one)).2
      have he := hz.2 _ _ hn he C.b
      rw [h2,h4] at he
      simp at he
    have hp := slope_pos (show C.move z j from ⟨h3,i,Ne.symm hn,he.symm⟩)
    have hm : ¬ C.move z i := fun h => h.1 hi
    rw [← hs,slope,if_neg hm] at hp
    exact (lt_irrefl _ hp)
  · have hp := slope_pos (show C.move z i from ⟨hi,j,hn,he⟩)
    have hm : ¬ C.move z j := fun h => (mul_ne_zero hi h.1) h1
    rw [hs,slope,if_neg hm] at hp
    exact lt_irrefl _ hp

theorem shifted_injective (hz : C.Keep z) : Function.Injective (C.shifted z) := by
  have hp : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨C.a⟩
  have hn : (0:ℝ) < Fintype.card V := by exact_mod_cast hp
  intro i j he
  unfold shifted at he
  have h1 := abs_le.mp (small_energy hz i)
  have h2 := abs_le.mp (small_energy hz j)
  have equal : C.slope z i = C.slope z j := by
    rcases lt_trichotomy (C.slope z i) (C.slope z j) with a|a|a
    · have h : (C.slope z i:ℝ) + 1 ≤ (C.slope z j:ℝ) := by exact_mod_cast a
      linarith [mul_le_mul_of_nonneg_left h hn.le]
    · exact a
    · have h : (C.slope z j:ℝ) + 1 ≤ (C.slope z i:ℝ) := by exact_mod_cast a
      linarith [mul_le_mul_of_nonneg_left h hn.le]
  rw [equal] at he
  exact slope_unique hz i j (add_right_cancel he) equal

end A57.Order.RootCode
end
