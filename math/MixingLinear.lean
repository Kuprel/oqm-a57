import math.MixingRecovery
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Choosing connectivity and the linear constraints before the word

The support of the space fixes all connected components. A single common
frame for the table gives linear forms in its free coordinates. Valid
words are exactly the bit vectors with binary edge scores avoiding ties
between the prescribed pairs of forms.
-/

set_option autoImplicit false
noncomputable section
namespace SpectralMixing.Layers
open Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Table

/-- A condition on the input space alone. -/
def Covers (T : Table V) : Prop := ∀ u v, ∃ B ∈ T.S, B u v ≠ 0

variable {T : Table V} {G : SimpleGraph V}

/-- A family fixes not just connectivity but the whole component partition. -/
theorem Valid.reachable_iff (h : T.Valid) (hg : G ∈ h.outputs) (u v : V) :
    G.Reachable u v ↔ ∃ B ∈ T.S, B u v ≠ 0 := by
  classical
  obtain ⟨hm,hl⟩ := (h.mem_outputs G).mp hg
  constructor
  · rintro ⟨p⟩
    refine ⟨G.adjMatrix ℝ ^ p.length,?_,?_⟩
    · obtain ⟨Q,hq,he⟩ := h.full.frame
      rw [he] at hm ⊢
      obtain ⟨z,hz⟩ := hm
      let D : Modes (G.adjMatrix ℝ) := ⟨z,Q,hq,mul_eq_one_comm.mp hq,hz.symm⟩
      exact ⟨D.energy ^ p.length,(D.pow_decomp p.length).symm⟩
    · rw [count_walks]
      have hp : Nonempty {q : G.Walk u v | q.length = p.length} := ⟨⟨p,rfl⟩⟩
      exact_mod_cast (Fintype.card_pos_iff.mpr hp).ne'
  · rintro ⟨B,hb,hne⟩
    obtain ⟨c,hc⟩ := hl v B hb
    by_contra hn
    apply hne
    rw [← hc u,combine,Matrix.sum_apply]
    refine sum_eq_zero fun k _ => ?_
    have : IsEmpty {p : G.Walk u v | p.length = k} := ⟨fun p => hn ⟨p.val⟩⟩
    simp [count_walks]

theorem Valid.connected_iff (h : T.Valid) (hg : G ∈ h.outputs) :
    G.Connected ↔ T.Covers := by
  let _ : Nonempty V := ⟨T.a⟩
  exact ⟨fun hc u v => (h.reachable_iff hg u v).mp (hc u v),
    fun hp => ⟨fun u v => (h.reachable_iff hg u v).mpr (hp u v)⟩⟩

abbrev Free (T : Table V) := ↥(T.pairs \ T.fixed)
abbrev Values (T : Table V) := T.Free → ℝ

def bits (T : Table V) (w : T.Bits) : T.Values := fun i => if w i then 1 else 0

/-- Put zero at the two marked loops. -/
def pad (T : Table V) : T.Values →ₗ[ℝ] (↥T.pairs → ℝ) where
  toFun x e := if h : e.val ∈ T.pairs \ T.fixed then x ⟨e.val,h⟩ else 0
  map_add' x y := by
    funext e
    by_cases h : e.val ∈ T.pairs \ T.fixed <;> simp only [Pi.add_apply,h,↓reduceDIte,add_zero]
  map_smul' s x := by
    funext e
    by_cases h : e.val ∈ T.pairs \ T.fixed <;> simp only [Pi.smul_apply,RingHom.id_apply,h,↓reduceDIte,smul_zero]

namespace Valid

/-- Complete arbitrary real coordinates by a single linear map. -/
def extend (h : T.Valid) : T.Values →ₗ[ℝ] Matrix V V ℝ :=
  T.S.subtype.comp (h.coordinates.symm.toLinearMap.comp T.pad)

theorem extend_bits (h : T.Valid) (w : T.Bits) :
    h.extend (T.bits w) = h.complete w := rfl

def score (h : T.Valid) (u v : V) : T.Values →ₗ[ℝ] ℝ where
  toFun x := h.extend x u v
  map_add' x y := by simp
  map_smul' t x := by simp

/-- The multiplier of a column in a fixed frame, linear in the free entries. -/
def multiplier (h : T.Valid) (Q : Matrix V V ℝ) (i : V) : T.Values →ₗ[ℝ] ℝ where
  toFun x := (Qᵀ * h.extend x * Q) i i
  map_add' x y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' t x := by simp

/-- One frame and one list of linear forms work for every possible word.
No adjacency matrix is used to choose them. -/
theorem linear_conditions (h : T.Valid) (Q : Matrix V V ℝ) (hq : Qᵀ * Q = 1)
    (he : T.S = space Q) (w : T.Bits) : h.Keep w ↔
        (∀ u v, h.score u v (T.bits w) = 0 ∨ h.score u v (T.bits w) = 1) ∧
        ∀ i j, i ≠ j → (∃ u, Q u i * Q u j ≠ 0) →
        h.multiplier Q i (T.bits w) ≠ h.multiplier Q j (T.bits w) := by
  let _ : Nonempty V := ⟨T.a⟩
  have hv := h.in_space w
  rw [he] at hv
  obtain ⟨z,hz⟩ := hv
  let D : Modes (h.complete w) := ⟨z,Q,hq,mul_eq_one_comm.mp hq,hz.symm⟩
  have hm (i : V) : h.multiplier Q i (T.bits w) = z i := by
    change (Qᵀ * h.complete w * Q) i i = z i
    rw [← hz]
    change (Qᵀ * (Q * diagonal z * Qᵀ) * Q) i i = z i
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hq,one_mul,Matrix.mul_assoc,hq,mul_one,
      diagonal_apply_eq]
  rw [Keep,he]
  apply and_congr_right
  intro _
  change Local (space D.Q) (h.complete w) ↔ _
  rw [local_iff D]
  constructor
  · rintro hs i j hij ⟨u,hu⟩ ht
    rw [hm,hm] at ht
    exact hu (hs i j hij ht u)
  · intro hs i j hij ht u
    by_contra hn
    apply hs i j hij ⟨u,hn⟩
    rw [hm,hm]
    exact ht

end Valid

/-- A finite list of rational weighted sums and prescribed comparisons. -/
structure Rules (T : Table V) where
  edge : V → V → T.Free → ℚ
  value : V → T.Free → ℚ
  compare : Finset (V × V)

def total (w : T.Bits) (weights : T.Free → ℚ) : ℚ :=
  ∑ e, if w e then weights e else 0

def Rules.Accept (R : Rules T) (w : T.Bits) : Prop :=
  (∀ u v, total w (R.edge u v) = 0 ∨ total w (R.edge u v) = 1) ∧
  ∀ i j, (i,j) ∈ R.compare → total w (R.value i) ≠ total w (R.value j)

/-- Preserve all equalities on a finite alphabet by a single rational linear
functional. The normalization fixes zero and one. -/
private theorem compress (S : Finset ℝ) (h₀ : 0 ∈ S) (h₁ : 1 ∈ S) :
    ∃ f : Module.Dual ℚ ℝ, f 1 = 1 ∧
      ∀ x ∈ S, ∀ y ∈ S, f x = f y ↔ x = y := by
  classical
  let I := {p : ↥S × ↥S // p.1.val ≠ p.2.val}
  let d : I → ℝ := fun i => i.val.1.val - i.val.2.val
  obtain ⟨f,hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℚ) d
    (fun i => sub_ne_zero.mpr i.property)
  have inj (x : ℝ) (hx : x ∈ S) (y : ℝ) (hy : y ∈ S) (he : f x = f y) : x = y := by
    by_contra hn
    apply hf ⟨(⟨x,hx⟩,⟨y,hy⟩),hn⟩
    change f (x-y) = 0
    rw [map_sub,he,sub_self]
  have h : f 1 ≠ 0 := fun he => one_ne_zero (inj 1 h₁ 0 h₀ (he.trans (map_zero f).symm))
  refine ⟨(f 1)⁻¹ • f,inv_mul_cancel₀ h,fun x hx y hy => ⟨fun he => ?_,fun he => by rw [he]⟩⟩
  exact inj x hx y hy (mul_left_cancel₀ (inv_ne_zero h) he)

theorem bits_sum (w : T.Bits) :
    T.bits w = ∑ e : T.Free, if w e then Pi.single e (1 : ℝ) else 0 := by
  funext i
  rw [Finset.sum_apply]
  change (if w i then (1 : ℝ) else 0) = _
  rw [Finset.sum_eq_single i]
  · cases w i <;> simp
  · intro j _ hji
    cases w j <;> simp [Ne.symm hji]
  · simp
theorem total_apply (f : Module.Dual ℚ ℝ) (r : T.Values →ₗ[ℝ] ℝ) (w : T.Bits) :
    total w (fun e => f (r (Pi.single e 1))) = f (r (T.bits w)) := by
  rw [bits_sum,map_sum,map_sum,total]
  exact sum_congr rfl fun e _ => by cases w e <;> simp

/-- A rational system is chosen once for the entire cube. Equality of its
non-edge scores and edge scores to 0 and 1 is exact, even for rejected words. -/
def Valid.Realizes (h : T.Valid) (R : Rules T) : Prop :=
  (∀ w, h.Keep w ↔ R.Accept w) ∧
  (∀ w u v, h.complete w u v = 0 ↔ total w (R.edge u v) = 0) ∧
  (∀ w u v, h.complete w u v = 1 ↔ total w (R.edge u v) = 1)

/-- Choose a common basis of the layers before considering any graph. -/
def Valid.basis (h : T.Valid) : Matrix V V ℝ := h.full.frame.choose

/-- All possible scalar sums, with no tests on their values. -/
def Valid.scalars (h : T.Valid) : Finset ℝ := by
  classical
  let Q := h.basis
  let E := (univ : Finset (T.Bits × V × V)).image fun p =>
    h.score p.2.1 p.2.2 (T.bits p.1)
  let Z := (univ : Finset (T.Bits × V)).image fun p => h.multiplier Q p.2 (T.bits p.1)
  exact insert (0 : ℝ) (insert 1 (E ∪ Z))

/-- Choose a functional by injectivity on the scalar alphabet alone. -/
def Valid.project (h : T.Valid) : Module.Dual ℚ ℝ :=
  (compress h.scalars (mem_insert_self ..) (mem_insert_of_mem (mem_insert_self ..))).choose

theorem Valid.project_one (h : T.Valid) : h.project 1 = 1 :=
  (compress h.scalars (mem_insert_self ..) (mem_insert_of_mem (mem_insert_self ..))).choose_spec.1

def Valid.weights (h : T.Valid) (r : T.Values →ₗ[ℝ] ℝ) (e : T.Free) : ℚ :=
  h.project (r (Pi.single e 1))

/-- Explicit coefficients. Neither the original walk test nor any graph
enters the selection of the frame, functional or list of comparisons. -/
def Valid.rules (h : T.Valid) : Rules T := by
  classical
  exact ⟨fun u v => h.weights (h.score u v), fun i => h.weights (h.multiplier h.basis i),
    univ.filter fun p => p.1 ≠ p.2 ∧ ∃ u, h.basis u p.1 * h.basis u p.2 ≠ 0⟩

theorem Valid.rules_spec (h : T.Valid) : h.Realizes h.rules := by
  classical
  let Q := h.basis
  let S := h.scalars
  let R := h.rules
  let f := h.project
  have h₀ : 0 ∈ S := mem_insert_self ..
  have h₁ : 1 ∈ S := mem_insert_of_mem (mem_insert_self ..)
  have hq := h.linear_conditions Q h.full.frame.choose_spec.1 h.full.frame.choose_spec.2
  have he (w : T.Bits) (u v : V) : h.score u v (T.bits w) ∈ S :=
    mem_insert_of_mem (mem_insert_of_mem (mem_union_left _
      (mem_image.mpr ⟨(w,u,v),mem_univ _,rfl⟩)))
  have hz (w : T.Bits) (i : V) : h.multiplier Q i (T.bits w) ∈ S :=
    mem_insert_of_mem (mem_insert_of_mem (mem_union_right _
      (mem_image.mpr ⟨(w,i),mem_univ _,rfl⟩)))
  have hf : f 1 = 1 := (compress S h₀ h₁).choose_spec.1
  have hi : ∀ x ∈ S, ∀ y ∈ S, f x = f y ↔ x = y := (compress S h₀ h₁).choose_spec.2
  have edge₀ (w : T.Bits) (u v : V) :
      h.score u v (T.bits w) = 0 ↔ total w (R.edge u v) = 0 := by
    have e := hi _ (he w u v) _ h₀
    rw [map_zero,← total_apply f (h.score u v) w] at e
    exact e.symm
  have edge₁ (w : T.Bits) (u v : V) :
      h.score u v (T.bits w) = 1 ↔ total w (R.edge u v) = 1 := by
    have e := hi _ (he w u v) _ h₁
    rw [hf,← total_apply f (h.score u v) w] at e
    exact e.symm
  have comp (i j : V) : (i,j) ∈ R.compare ↔ i ≠ j ∧ ∃ u, Q u i * Q u j ≠ 0 := by
    simp [R,rules,Q]
  have val (w : T.Bits) (i j : V) :
      h.multiplier Q i (T.bits w) = h.multiplier Q j (T.bits w) ↔
      total w (R.value i) = total w (R.value j) := by
    have e := hi _ (hz w i) _ (hz w j)
    rw [← total_apply f (h.multiplier Q i) w,← total_apply f (h.multiplier Q j) w] at e
    exact e.symm
  refine ⟨?_,edge₀,edge₁⟩
  intro w
  change h.Keep w ↔ R.Accept w
  rw [hq,Rules.Accept]
  simp only [edge₀,edge₁,comp,ne_eq,val,and_imp]

theorem Valid.rational_rules (h : T.Valid) : ∃ R : Rules T, h.Realizes R :=
  ⟨h.rules,h.rules_spec⟩

def Valid.draw (h : T.Valid) (w : T.Bits) : SimpleGraph V where
  Adj u v := total w (h.rules.edge u v) = 1
  symm := by
    constructor
    intro u v he
    apply (h.rules_spec.2.2 w v u).mp
    exact (h.full.symmetric _ (h.in_space w)).apply u v |>.trans
      ((h.rules_spec.2.2 w u v).mpr he)
  loopless := by
    constructor
    intro u he
    have hh := (h.rules_spec.2.2 w u u).mpr he
    rw [h.diag_zero] at hh
    exact zero_ne_one hh

theorem Valid.draw_eq (h : T.Valid) (w : T.Bits) : h.draw w = h.graph w := by
  ext u v
  exact (h.rules_spec.2.2 w u v).symm

def Valid.linearOutputs (h : T.Valid) : Finset (SimpleGraph V) := by
  classical
  exact (univ.filter h.rules.Accept).image h.draw

theorem Valid.linearOutputs_eq (h : T.Valid) : h.linearOutputs = h.outputs := by
  classical
  have he : h.rules.Accept = h.Keep := funext fun w => propext (h.rules_spec.1 w).symm
  unfold linearOutputs outputs
  rw [show h.draw = h.graph from funext h.draw_eq]
  congr 1
  ext w
  simp only [mem_filter,he]

end Table

/-- Only spaces that cover every pair are used. No connectivity filter on
finished graphs is needed. -/
def coveredOutputs (V : Type*) [Fintype V] [DecidableEq V] : Finset (SimpleGraph V) := by
  classical
  exact (univ : Finset {T : Table V // T.Valid ∧ T.Covers}).biUnion fun T =>
    T.property.1.linearOutputs

theorem mem_coveredOutputs (G : SimpleGraph V) [DecidableRel G.Adj] :
    G ∈ coveredOutputs V ↔ G.Connected ∧ (averageMixing G).rank = 2 := by
  classical
  constructor
  · intro hg
    obtain ⟨⟨T,h,hc⟩,_,hw⟩ := mem_biUnion.mp hg
    let _ : Nonempty V := ⟨T.a⟩
    change G ∈ h.linearOutputs at hw
    rw [h.linearOutputs_eq] at hw
    exact ⟨(h.connected_iff hw).mpr hc,
      (mem_allGraphs G).mp (mem_biUnion.mpr ⟨⟨T,h⟩,mem_univ _,hw⟩)⟩
  · rintro ⟨hc,hr⟩
    let _ := hc.nonempty
    obtain ⟨⟨T,h⟩,_,hw⟩ := mem_biUnion.mp ((mem_allGraphs G).mpr hr)
    refine mem_biUnion.mpr ⟨⟨T,h,(h.connected_iff hw).mp hc⟩,mem_univ _,?_⟩
    change G ∈ h.linearOutputs
    rwa [h.linearOutputs_eq]

end SpectralMixing.Layers
end
