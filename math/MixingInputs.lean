import math.MixingRecipe

/-!
# Validation of the integer inputs

The rational checks on the raw layers and interpolation matrix give
precisely a valid covering table with an ordered basis. Conversely each
such abstract table is realized by finite data accepted by these checks.
-/

set_option autoImplicit false
noncomputable section
namespace SpectralMixing.Layers.Exact
open Matrix Finset Submodule

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem digit_iff (x : ℝ) : x ∈ alphabet V ↔ ∃ d : Digit V, (readDigit (V := V) d : ℝ) = x := by
  rw [alphabet,mem_insert]
  constructor
  · rintro (rfl|h)
    · exact ⟨none, by simp [readDigit]⟩
    · obtain ⟨k,hk,rfl⟩ := mem_image.mp h
      exact ⟨some ⟨k,mem_range.mp hk⟩,by simp [readDigit]⟩
  · rintro ⟨_|k,rfl⟩
    · exact Or.inl (by simp [readDigit])
    · exact Or.inr (mem_image.mpr ⟨k.val,mem_range.mpr k.isLt,by simp [readDigit]⟩)

namespace Recipe
variable (D : Recipe V)

def realLayer (i : V) : Matrix V V ℝ := liftMatrix (D.layer i)

theorem in_set (i : V) : D.realLayer i ∈ palette V := by
  apply in_palette
  exact fun u v => (digit_iff _).mpr ⟨D.data i u v,rfl⟩

/-- Forget the order of the n layers, the interpolation rows and the skew basis. -/
def table : Table V where
  layers := ⟨span ℝ (Set.range D.realLayer),by
    classical
    refine mem_image.mpr ⟨univ.image D.realLayer,mem_powerset.mpr ?_,?_⟩
    · intro M h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact D.in_set i
    · rw [coe_image,coe_univ,Set.image_univ]⟩
  a := D.a
  b := D.b
  pairs := D.positions

theorem mem (i : V) : D.realLayer i ∈ D.table.S :=
  subset_span (Set.mem_range_self i)

theorem repr {A : Matrix V V ℝ} (ha : A ∈ D.table.S) :
    ∃ c : V → ℝ, ∑ i, c i • D.realLayer i = A :=
  (mem_span_range_iff_exists_fun ℝ).mp ha

theorem covers_iff : D.table.Covers ↔ ∀ u v, ∃ i, D.layer i u v ≠ 0 := by
  constructor
  · intro h u v
    obtain ⟨A,ha,hne⟩ := h u v
    obtain ⟨c,rfl⟩ := D.repr ha
    by_contra! hz
    apply hne
    rw [Matrix.sum_apply]
    exact sum_eq_zero fun i _ => by
      change c i * (D.layer i u v : ℝ) = 0
      rw [hz,Rat.cast_zero,mul_zero]
  · intro h u v
    obtain ⟨i,hi⟩ := h u v
    exact ⟨_,D.mem i,show (D.layer i u v : ℝ) ≠ 0 by exact_mod_cast hi⟩

theorem symmetry_iff : (∀ A ∈ D.table.S, A.IsSymm) ↔ ∀ i, (D.layer i)ᵀ = D.layer i := by
  constructor
  · intro h i
    exact lift_injective (h _ (D.mem i))
  · intro h A ha
    obtain ⟨c,rfl⟩ := D.repr ha
    change (∑ i, c i • D.realLayer i)ᵀ = _
    rw [Matrix.transpose_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.transpose_smul]
    exact congrArg (c i • ·) (congrArg liftMatrix (h i))

theorem commute_iff :
    (∀ A ∈ D.table.S, ∀ B ∈ D.table.S, Commute A B) ↔
      ∀ i j, D.layer i * D.layer j = D.layer j * D.layer i := by
  constructor
  · intro h i j
    apply lift_injective
    rw [lift_mul,lift_mul]
    exact (h _ (D.mem i) _ (D.mem j)).eq
  · intro h A ha B hb
    obtain ⟨a,rfl⟩ := D.repr ha
    obtain ⟨b,rfl⟩ := D.repr hb
    refine Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => ?_
    have hc : Commute (D.realLayer i) (D.realLayer j) := by
      show liftMatrix _ * liftMatrix _ = liftMatrix _ * liftMatrix _
      rw [← lift_mul,← lift_mul,h]
    exact (hc.smul_left _).smul_right _

theorem loops_iff : Loops D.table.S D.a D.b ↔ D.LoopTest := by
  have le (i u : V) : (D.delta i u : ℝ) = D.realLayer i u u - D.realLayer i D.a D.a :=
    Rat.cast_sub _ _
  constructor
  · rintro ⟨⟨B,hb,hn⟩,hl⟩
    refine ⟨?_,?_⟩
    · by_contra! hz
      obtain ⟨c,rfl⟩ := D.repr hb
      apply hn
      rw [Matrix.sum_apply,Matrix.sum_apply]
      refine sum_congr rfl fun i _ => ?_
      have he := le i D.b
      rw [hz,Rat.cast_zero,eq_comm,sub_eq_zero] at he
      simp [Matrix.smul_apply,he]
    · intro i j u
      obtain ⟨t,ht⟩ := hl u
      apply (Rat.cast_inj (α := ℝ)).mp
      simp only [Rat.cast_mul,le,ht _ (D.mem i),ht _ (D.mem j)]
      ring
  · rintro ⟨⟨j,hj⟩,hd⟩
    have hn : (D.delta j D.b : ℝ) ≠ 0 := by exact_mod_cast hj
    refine ⟨⟨_,D.mem j,?_⟩,?_⟩
    · rw [le] at hn
      exact (sub_ne_zero.mp hn).symm
    · intro u
      let t := (D.delta j u : ℝ) / (D.delta j D.b : ℝ)
      refine ⟨t,fun A ha => ?_⟩
      obtain ⟨c,rfl⟩ := D.repr ha
      rw [Matrix.sum_apply,Matrix.sum_apply,Matrix.sum_apply,Finset.mul_sum,Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      have hi : (D.delta i u : ℝ) * (D.delta j D.b : ℝ) =
          (D.delta j u : ℝ) * (D.delta i D.b : ℝ) := by exact_mod_cast hd i j u
      have h1 : D.realLayer i u u - D.realLayer i D.a D.a =
          t * (D.realLayer i D.b D.b - D.realLayer i D.a D.a) := by
        rw [← le,← le]
        unfold t
        rw [div_mul_eq_mul_div,eq_div_iff hn]
        exact hi
      simp only [Matrix.smul_apply,smul_eq_mul]
      linear_combination c i * h1

omit [DecidableEq V] in
private theorem row_mul (c : V → ℝ) (i : V) :
    (liftMatrix D.rows *ᵥ c) i =
      (∑ j, c j • D.realLayer j) (D.cell i).1 (D.cell i).2 := by
  rw [Matrix.sum_apply,Matrix.mulVec,dotProduct]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem cell_mem (i : V) : D.cell i ∈ D.positions := mem_image_of_mem _ (mem_univ _)

theorem det_iff :
    D.rows.det ≠ 0 ↔ LinearIndependent ℝ D.realLayer ∧ Function.Injective D.table.restrict := by
  rw [det_cast,← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,
      ← Matrix.mulVec_injective_iff_isUnit]
  constructor
  · intro h
    refine ⟨Fintype.linearIndependent_iff.mpr ?_,?_⟩
    · intro c hc
      have eq : c = 0 := h (by
        rw [Matrix.mulVec_zero]
        funext i
        rw [D.row_mul,hc]
        exact rfl)
      exact fun i => congrFun eq i
    · rintro ⟨A,ha⟩ ⟨B,hb⟩ eq
      obtain ⟨a,rfl⟩ := D.repr ha
      obtain ⟨b,rfl⟩ := D.repr hb
      have he : a = b := h (by
        funext i
        rw [D.row_mul,D.row_mul]
        exact congrFun eq ⟨D.cell i,D.cell_mem i⟩)
      subst b
      rfl
  · rintro ⟨hi,h⟩
    rw [← Matrix.coe_mulVecLin,← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro c hc
    let A : D.table.S := ⟨∑ i, c i • D.realLayer i,
      D.table.S.sum_mem fun i _ => D.table.S.smul_mem _ (D.mem i)⟩
    have hz : A = 0 := by
      apply h
      funext e
      obtain ⟨p,hp⟩ := e
      obtain ⟨i,_,rfl⟩ := mem_image.mp (show p ∈ D.positions from hp)
      exact (D.row_mul c i).symm.trans (congrFun hc i)
    exact funext (Fintype.linearIndependent_iff.mp hi c (congrArg Subtype.val hz))

theorem positions_card (h : D.rows.det ≠ 0) :
    D.positions.card = Fintype.card V := by
  have hi : Function.Injective D.cell := by
    have hc := Matrix.linearIndependent_cols_of_det_ne_zero
      (show D.rowsᵀ.det ≠ 0 by rw [Matrix.det_transpose]; exact h)
    intro i j he
    apply hc.injective
    funext k
    change D.layer k (D.cell i).1 (D.cell i).2 = D.layer k (D.cell j).1 (D.cell j).2
    rw [he]
  rw [positions,card_image_of_injective _ hi,card_univ]

/-- These are exactly the abstract table conditions together with the
two enumerated bases. The skew basis depends only on the input layers. -/
theorem ready_iff :
    D.Ready ↔ D.table.Valid ∧ D.table.Covers ∧ LinearIndependent ℝ D.realLayer ∧
      BasisTest D.skew D.pick := by
  rw [Ready,exactDet_eq,← D.symmetry_iff,← D.commute_iff,← D.covers_iff,← D.loops_iff]
  constructor
  · rintro ⟨hs,hc,hv,hl,hm,ha,hd,hb⟩
    obtain ⟨hi,hr⟩ := D.det_iff.mp hd
    exact ⟨⟨⟨finrank_span_eq_card hi,hs,hc⟩,hl,hm,ha,D.positions_card hd,hr⟩,hv,hi,hb⟩
  · rintro ⟨h,hv,hi,hb⟩
    exact ⟨h.full.symmetric,h.full.commute,hv,h.loops,h.marked,h.stars,
      D.det_iff.mpr ⟨hi,h.independent⟩,hb⟩

private theorem eq_table {T U : Table V} (h : T.S = U.S)
    (ha : T.a = U.a) (hb : T.b = U.b) (hp : T.pairs = U.pairs) : T = U := by
  cases T
  cases U
  rw [Table.mk.injEq]
  exact ⟨Subtype.ext h,ha,hb,hp⟩

/-- Every valid covering table, with its actual markings and its actual
free pairs, can be encoded before a single bit is chosen. -/
theorem encode {T : Table V} (h : T.Valid) (hc : T.Covers) :
    ∃ D : Recipe V, D.Ready ∧ D.table = T := by
  classical
  obtain ⟨B,hi,hb,hs⟩ := h.full.bounded_basis T.layers.property
  have digits (i u v : V) : ∃ d : Digit V, (readDigit (V := V) d : ℝ) = B i u v := by
    apply (digit_iff _).mp
    obtain ⟨f,_,hf⟩ := mem_image.mp (hb i)
    rw [← hf]
    exact (f u v).property
  choose data he using digits
  let e := Fintype.equivOfCardEq (show Fintype.card V = Fintype.card ↥T.pairs by
    rw [Fintype.card_coe,h.size])
  let E : Recipe V := ⟨data,T.a,T.b,fun k => (e k).val,∅⟩
  obtain ⟨s,hsb⟩ := basis_exists E.skew
  let R := {E with pick := s}
  have hr : R.realLayer = B := by
    funext i
    ext u v
    exact he i u v
  have hp : R.positions = T.pairs := by
    ext p
    constructor
    · intro h'
      obtain ⟨k,_,rfl⟩ := mem_image.mp h'
      exact (e k).property
    · intro h'
      obtain ⟨k,hk⟩ := e.surjective ⟨p,h'⟩
      exact mem_image.mpr ⟨k,mem_univ _,congrArg Subtype.val hk⟩
  have ht : R.table = T := by
    refine eq_table ?_ rfl rfl hp
    change span ℝ (Set.range R.realLayer) = T.S
    rw [hr,hs]
  refine ⟨R,R.ready_iff.mpr ?_,ht⟩
  rw [ht,hr]
  exact ⟨h,hc,hi,hsb⟩

end Recipe
end SpectralMixing.Layers.Exact
end
