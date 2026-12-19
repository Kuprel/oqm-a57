import A57.Search.Branch

/-!
# A finite prefix search

A configuration supplies one magnitude column at each position. Only
indices below the order are used. The search extends each surviving
prefix by all possible signs on the next column, keeping a fixed sign at
zero. Diagonal and cross inner products are checked at every stage.
-/

set_option autoImplicit false
noncomputable section
namespace A57.Search
open Finset
open scoped Classical

variable {V : Type*} [Fintype V]

abbrev Word (V : Type*) := ℕ → V → Bool

def first (V : Type*) [Fintype V] := Fintype.card V / 64

structure Plan (V : Type*) where
  m : ℕ → V → ℝ
  a : ℝ
  ε : ℝ

namespace Plan
variable (P : Plan V)

def col (x : Word V) (i : ℕ) : V → ℝ := signAt (x i) (P.m i)

structure Regular : Prop where
  order : 1 ≤ Fintype.card V
  positive : 0 < P.a
  max : P.a ≤ 1
  tolerance : 0 ≤ P.ε
  small : 1000*(Fintype.card V:ℝ)^3 * P.ε ≤ P.a

structure Good (j : ℕ) (x : Word V) : Prop where
  zero : ∀ i < j, ∀ v, P.m i v = 0 → x i v = true
  unit : ∀ i < j, ∀ v, |P.col x i v| ≤ 1
  early : ∀ i < j, i < first V → ∀ v, (Fintype.card V:ℝ)*(P.col x i v)^2 ≤ 4
  gram : ∀ i < j, ∀ k < j,
    |(∑ v, P.col x i v * P.col x k v) - if i = k then 1 else 0| ≤ P.ε

def children (j : ℕ) (x : Word V) : Finset (V → Bool) :=
  univ.filter fun y => P.Good (j+1) (Function.update x j y)

def prefixes : ℕ → Finset (Word V)
  | 0 => {fun _ _ => true}
  | j + 1 => (prefixes j).biUnion fun x => (P.children j x).image (Function.update x j)

def front (j : ℕ) (x : Word V) (v : V) (i : Fin j) := P.col x i.val v

theorem good_prefix (j : ℕ) {x : Word V} (h : x ∈ P.prefixes j) : P.Good j x := by
  cases j with
  | zero => constructor <;> intro i hi <;> omega
  | succ j =>
    rw [prefixes] at h
    obtain ⟨w,_,hx⟩ := mem_biUnion.mp h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hy).2

theorem captures (j : ℕ) (x : Word V) (h : P.Good j x) :
    ∃ y ∈ P.prefixes j, ∀ i < j, y i = x i := by
  induction j with
  | zero => exact ⟨_,by rw [prefixes]; exact mem_singleton_self _,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ j ih =>
    have hj : P.Good j x := by
      refine ⟨fun i hi => h.zero i (by omega), fun i hi => h.unit i (by omega),
        fun i hi => h.early i (by omega), fun i hi k hk => h.gram i (by omega) k (by omega)⟩
    obtain ⟨w,hw,he⟩ := ih hj
    let y := Function.update w j (x j)
    have hy (i : ℕ) (hi : i < j+1) : y i = x i := by
      by_cases t : i = j
      · simp [y,t]
      · rw [show y i = w i from Function.update_of_ne t _ _,he i (by omega)]
    refine ⟨y,?_,hy⟩
    rw [prefixes]
    refine mem_biUnion.mpr ⟨w,hw,mem_image.mpr ⟨x j,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩⟩
    change P.Good (j+1) y
    have eq (i) (hi : i < j+1) : P.col y i = P.col x i := by rw [col,col,hy i hi]
    constructor
    · intro i hi
      rw [hy i hi]
      exact h.zero i hi
    · intro i hi
      rw [eq i hi]
      exact h.unit i hi
    · intro i hi
      rw [eq i hi]
      exact h.early i hi
    · intro i hi k hk
      rw [eq i hi,eq k hk]
      exact h.gram i hi k hk

theorem children_fit (j : ℕ) (x : Word V) :
    fits (P.front j x) (P.m j) P.ε (P.children j x) := by
  intro y hy
  have h : P.Good (j+1) (Function.update x j y) := (mem_filter.mp hy).2
  constructor
  · simpa only [Function.update_self] using h.zero j (Nat.lt_succ_self _)
  · intro i
    have hi := i.isLt
    have hj : j ≠ i.val := by omega
    have e := h.gram j (Nat.lt_succ_self j) i.val (by omega)
    simpa only [if_neg hj,sub_zero,front,col,Function.update_self,
      Function.update_of_ne (Ne.symm hj)] using e

theorem test_front (h : P.Regular) {j : ℕ} (hj : j ≤ Fintype.card V)
    {x : Word V} (hx : P.Good j x) : Test (P.front j x) P.a P.ε := by
  refine ⟨by simpa using hj,h.order,fun u i => hx.unit _ i.isLt u,h.positive,
    h.max,h.tolerance,h.small,fun i k => ?_⟩
  simpa only [front,Fin.val_inj] using hx.gram _ i.isLt _ k.isLt

theorem early_front {j : ℕ} {x : Word V} (hx : P.Good j x)
    (hj : j < first V) : Early (P.front j x) := by
  unfold first at hj
  rw [Early,Fintype.card_fin]
  exact ⟨by omega,fun u i => hx.early _ i.isLt (i.isLt.trans hj) u⟩

def charge (j : ℕ) := 15*(Fintype.card V + (band (P.m j) P.a).card) -
    (15*j + if j < first V then j else 0)

theorem child_bound (h : P.Regular) {j : ℕ} (hj : j < Fintype.card V)
    {x : Word V} (hx : x ∈ P.prefixes j) :
    (P.children j x).card^15 ≤ 2^P.charge j := by
  have hg := P.good_prefix j hx
  have he := (P.test_front h hj.le hg).extensions (P.children_fit j x) (first V)
    (fun h => P.early_front hg (by simpa using h))
  rw [Fintype.card_fin] at he
  apply le_of_mul_le_mul_right _ (by positivity :
    0 < 2^(15*j + if j < first V then j else 0))
  rw [← pow_add,charge,Nat.sub_add_cancel]
  · exact he
  · unfold first
    split <;> omega

theorem prefix_bound (h : P.Regular) {j : ℕ} (hj : j ≤ Fintype.card V) :
    (P.prefixes j).card^15 ≤ 2^(∑ i ∈ range j, P.charge i) := by
  induction j with
  | zero => simp [prefixes]
  | succ j ih =>
    specialize ih (by omega)
    rw [prefixes,sum_range_succ,pow_add]
    rcases (P.prefixes j).eq_empty_or_nonempty with e|he
    · simp [e]
    obtain ⟨x,hx,hmax⟩ := exists_max_image (P.prefixes j)
      (fun x => (P.children j x).card) he
    apply le_trans _ (Nat.mul_le_mul ih (P.child_bound h (j := j) (by omega) hx))
    rw [← mul_pow]
    apply Nat.pow_le_pow_left
    apply card_biUnion_le.trans
    simpa only [smul_eq_mul] using sum_le_card_nsmul (P.prefixes j)
      (fun y => ((P.children j y).image (Function.update y j)).card)
      (P.children j x).card (fun y hy => card_image_le.trans (hmax y hy))

end Plan
end A57.Search
end
