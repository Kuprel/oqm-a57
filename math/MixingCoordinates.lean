import math.MixingRational

/-!
# Coordinates for arbitrary admissible marks

Every pair of distinct loop labels works. If a member vanishes on the two
marked rows, its square vanishes on both loops, hence on the full diagonal.
Symmetry then forces the matrix itself to vanish.
-/

set_option autoImplicit false
noncomputable section
namespace SpectralMixing.Layers
open Matrix Module Submodule Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Space V} {a b : V}

theorem Full.one (h : Full S) : (1 : Matrix V V ℝ) ∈ S := by
  obtain ⟨Q,hq,rfl⟩ := h.frame
  refine ⟨1,?_⟩
  change Q * diagonal (fun _ : V => (1 : ℝ)) * Qᵀ = 1
  rw [diagonal_one,mul_one,mul_eq_one_comm.mp hq]

theorem Full.product (h : Full S) {B C : Matrix V V ℝ} (hb : B ∈ S) (hc : C ∈ S) :
    B * C ∈ S := by
  obtain ⟨Q,hq,rfl⟩ := h.frame
  obtain ⟨x,rfl⟩ := hb
  obtain ⟨y,rfl⟩ := hc
  refine ⟨fun i => x i * y i,?_⟩
  change Q * diagonal _ * Qᵀ = Q * diagonal x * Qᵀ * (Q * diagonal y * Qᵀ)
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ Qᵀ Q,hq,mul_one,
    Matrix.mul_assoc Q (diagonal x) (diagonal y),diagonal_mul_diagonal]

/-- Evaluation at a pair, as a linear functional on the whole family. -/
def cell (S : Space V) (e : V × V) : Module.Dual ℝ S where
  toFun M := M.val e.1 e.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem Full.two_rows (h : Full S) (hl : Loops S a b) (M : S)
    (hm : ∀ u v, u = a ∨ u = b → M.val u v = 0) : M = 0 := by
  have hz (u : V) (hu : u = a ∨ u = b) : (M.val * M.val) u u = 0 := by
    simp [Matrix.mul_apply,hm u _ hu]
  apply Subtype.ext
  ext i j
  obtain ⟨t,ht⟩ := hl.2 i
  have e := ht _ (h.product M.property M.property)
  rw [hz a (Or.inl rfl),hz b (Or.inr rfl),mul_zero,mul_zero,add_zero,Matrix.mul_apply] at e
  have symm := (h.symmetric M.val M.property).apply
  have he : ∑ v, M.val i v ^ 2 = 0 := by
    refine Eq.trans (sum_congr rfl fun v _ => ?_) e
    rw [symm i v,sq]
  exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg
    (fun _ _ => sq_nonneg _)).mp he j (mem_univ _))

theorem Full.two_loops (h : Full S) (hl : Loops S a b) :
    LinearIndepOn ℝ (cell S) {(a,a),(b,b)} := by
  obtain ⟨M,hm,hne⟩ := hl.1
  have hab : (a,a) ≠ (b,b) := fun e => hne (by rw [show a = b from congrArg Prod.fst e])
  let J : S := ⟨1,h.one⟩
  have hJ (u : V) : cell S (u,u) J = 1 := Matrix.one_apply_eq _
  have ha : cell S (a,a) ≠ 0 := by
    intro he
    have he' := hJ a
    rw [he,LinearMap.zero_apply] at he'
    exact zero_ne_one he'
  rw [linearIndepOn_pair_iff _ hab ha]
  intro t ht
  have e := LinearMap.congr_fun ht J
  rw [LinearMap.smul_apply,hJ,hJ,smul_eq_mul,mul_one] at e
  rw [e,one_smul] at ht
  exact hne (LinearMap.congr_fun ht ⟨M,hm⟩)

/-- The stars span the dual for any admissible choice of two marks. -/
theorem Full.stars (h : Full S) (hl : Loops S a b) :
    span ℝ (cell S '' {p | p.1 = a ∨ p.1 = b}) = ⊤ := by
  apply Submodule.span_eq_top_of_ne_zero
  intro M hm
  by_contra! hn
  exact hm (h.two_rows hl M fun i j hi => hn _ ⟨(i,j),hi,rfl⟩)

theorem Full.coordinates (h : Full S) (hl : Loops S a b) (hs : S ∈ spaces V) :
    ∃ T : Table V, T.Valid ∧ T.S = S ∧ T.a = a ∧ T.b = b := by
  classical
  let U : Set (V × V) := {p | p.1 = a ∨ p.1 = b}
  have hm : ({(a,a),(b,b)} : Set (V × V)) ⊆ U := by
    intro e he
    rcases he with rfl|he
    · exact Or.inl rfl
    · rw [Set.mem_singleton_iff.mp he]
      exact Or.inr rfl
  obtain ⟨R,hR,hf,sp,li⟩ := exists_linearIndepOn_extension (h.two_loops hl) hm
  have htop : span ℝ (cell S '' R) = ⊤ := by
    apply top_unique
    rw [← h.stars hl]
    exact span_le.mpr sp
  let T : Table V := ⟨⟨S,hs⟩,a,b,R.toFinset⟩
  have hmem (p : V × V) : p ∈ T.pairs ↔ p ∈ R := Set.mem_toFinset
  refine ⟨T,⟨h,hl,?_,?_,?_,?_⟩,rfl,rfl,rfl⟩
  · intro e he
    apply (hmem e).mpr
    apply hf
    change e ∈ ({(a,a),(b,b)} : Finset (V × V)) at he
    simpa using he
  · rintro ⟨u,v⟩ he
    obtain ⟨hp,hn⟩ := mem_sdiff.mp he
    have hu : u = a ∨ u = b := hR ((hmem _).mp hp)
    refine ⟨hu,?_⟩
    intro huv
    change u = v at huv
    subst v
    apply hn
    change (u,u) ∈ ({(a,a),(b,b)} : Finset (V × V))
    rcases hu with rfl|rfl <;> simp
  · have hi : LinearIndependent ℝ (fun p : R => cell S p.val) := li
    have hd := finrank_span_eq_card hi
    rw [Set.image_eq_range] at htop
    change span ℝ (Set.range fun p : R => cell S p.val) = ⊤ at htop
    rw [htop,finrank_top,Subspace.dual_finrank_eq,h.dimension] at hd
    change R.toFinset.card = _
    simpa using hd.symm
  · rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro X hx
    change ↥S at X
    have hall (f : Module.Dual ℝ S) : f X = 0 := by
      have hmem' : f ∈ span ℝ (cell S '' R) := by rw [htop]; exact mem_top
      induction hmem' using span_induction with
      | mem f hf =>
        obtain ⟨p,hp,rfl⟩ := hf
        exact congrFun hx ⟨p,(hmem p).mpr hp⟩
      | zero => exact rfl
      | add x y _ _ hx hy => rw [LinearMap.add_apply,hx,hy,zero_add]
      | smul t x _ hx => rw [LinearMap.smul_apply,hx,smul_zero]
    exact h.two_rows hl X (fun i j _ => hall (cell S (i,j)))

/-- The palette description always permits exactly n independent integer layers. -/
theorem Full.bounded_basis (h : Full S) (hs : S ∈ spaces V) :
    ∃ B : V → Matrix V V ℝ, LinearIndependent ℝ B ∧
      (∀ i, B i ∈ palette V) ∧ span ℝ (Set.range B) = S := by
  classical
  obtain ⟨P,hp,rfl⟩ := mem_image.mp hs
  obtain ⟨b,hb,he,hi⟩ := exists_linearIndependent ℝ (↑P : Set (Matrix V V ℝ))
  let _ := (P.finite_toSet.subset hb).fintype
  have hd := finrank_span_eq_card hi
  rw [Subtype.range_coe,he,h.dimension] at hd
  let e := Fintype.equivOfCardEq hd
  refine ⟨Subtype.val ∘ e, hi.comp e e.injective,fun i => ?_, ?_⟩
  · exact (mem_powerset.mp hp) (hb (e i).property)
  · rw [Set.range_comp,e.surjective.range_eq,Set.image_univ,
      Subtype.range_coe,he]

end SpectralMixing.Layers
end
