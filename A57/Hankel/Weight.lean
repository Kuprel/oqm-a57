import A57.Hankel.Rules

/-!
# Weight bounds for the rational test

Every safe set has at most n eligible vectors. Equality makes them an
orthonormal basis, leaving no possibility of selecting only part of
a bucket of vectors with the same fractional coordinates.
-/
set_option autoImplicit false
namespace A57.Hankel.Space
open Matrix Finset A57.Boundary SpectralMixing.Layers.Exact
variable {V : Type*} [Fintype V] [LinearOrder V] {S : Space V}
  {w : Word V} {p : Pivots V} {U : Finset (Vec V)} {x y : Vec V}

theorem det (h : S.Valid w p) : S.B.det ≠ 0 := by
  rw [← exactDet_eq]
  exact h.invertible

theorem accepted :
    U ∈ S.hits w p ↔ S.Valid w p ∧ U ⊆ S.keys p ∧ S.Good p U := by
  by_cases h : S.Valid w p <;> simp [hits,h,supports_eq]

theorem in_pool (h : S.Valid w p) :
    x ∈ S.pool p ↔ S.Eligible x ∧ ∀ i, ∃ d : ℕ,
      d ≤ Fintype.card V ^ (p i).2.val ∧ (S.B *ᵥ x) i = d := by
  rw [pool_eq,mem_filter]
  constructor
  · rintro ⟨hm,hx⟩
    obtain ⟨a,_,rfl⟩ := mem_image.mp hm
    exact ⟨hx,fun i => ⟨(a i).val,Nat.le_of_lt_succ (a i).isLt,
      congrFun (solve_eq (det h) (fun j => ((a j).val : ℚ))) i⟩⟩
  · rintro ⟨hx,he⟩
    choose d hd he using he
    let a : Samples V p := fun i => ⟨d i,Nat.lt_succ_of_le (hd i)⟩
    refine ⟨mem_image.mpr ⟨a,mem_univ _,?_⟩,hx⟩
    change solve S.B (fun i => (d i : ℚ)) = x
    rw [← show S.B *ᵥ x = fun i => (d i : ℚ) from funext he,solve_unique (det h)]

theorem eligible (hx : x ∈ S.shell p U) : S.Eligible x := by
  have hm := (mem_filter.mp hx).1
  rw [pool_eq] at hm
  exact (mem_filter.mp hm).2

theorem compatible (h : S.Valid w p) (hx : S.Eligible x) (hy : S.Eligible y) :
    S.Compatible (residue x) (residue y) ↔
      Whole (product S.B x y) ∧ Whole (product S.C x y) :=
  and_congr (residue_test h.integralB h.symmetric hx.1 hy.1)
    (residue_test h.integralC h.shifted hx.2.1 hy.2.1)

theorem pair (h : S.Valid w p) (hu : S.Safe U)
    (hx : x ∈ S.shell p U) (hy : y ∈ S.shell p U) :
    product S.B x y = (if x = y then 1 else 0) ∧ Whole (product S.C x y) := by
  have ex := eligible hx
  have ey := eligible hy
  obtain ⟨hg,hc⟩ := (compatible h ex ey).mp (hu _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2)
  refine ⟨?_,hc⟩
  split
  · next he => rw [he]; exact ey.2.2.1
  · exact orthogonal h.symmetric ((positive_iff h.symmetric).mp h.definite)
      ex.2.2.1 ey.2.2.1 ex.2.2.2.1 ey.2.2.2.1 hg ‹x ≠ y›

theorem independent (h : S.Valid w p) (hu : S.Safe U) :
    LinearIndependent ℚ (fun x : ↥(S.shell p U) => x.val) := by
  refine linearIndependent_iff'.mpr fun s f he x hx => ?_
  have hz := congrArg (fun z => product S.B x.val z) he
  have eval (y : ↥(S.shell p U)) :
      x.val ⬝ᵥ (S.B *ᵥ y.val) = if x = y then 1 else 0 := by
    change product S.B x.val y.val = _
    simp only [(pair h hu x.property y.property).1,Subtype.val_inj]
  simpa [product,mulVec_sum,mulVec_smul,dotProduct_sum,dotProduct_smul,eval,hx] using hz

theorem capacity (h : S.Valid w p) (hu : S.Safe U) :
    (S.shell p U).card ≤ Fintype.card V := by
  simpa only [Module.finrank_pi,Fintype.card_coe] using
    (independent h hu).fintype_card_le_finrank

theorem support_eq (hu : U ⊆ S.keys p) : (S.shell p U).image residue = U := by
  refine Subset.antisymm ?_ ?_
  · intro g hg
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hg
    exact (mem_filter.mp hx).2
  · intro g hg
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (hu hg)
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hg⟩,rfl⟩

end A57.Hankel.Space
