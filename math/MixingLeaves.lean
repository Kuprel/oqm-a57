import math.MixingDegrees
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Rank two at a leaf and at a two-edge arm

All coordinates of the split modes at a leaf are nonzero. A two-edge arm
then gives a quartic polynomial annihilating all the distinct energies.
-/

set_option autoImplicit false
noncomputable section
namespace SpectralMixing
open Matrix Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {x y z : V}

namespace Leaf

omit [DecidableEq V] in
theorem unique_adj (hx : G.degree x = 1) (h : G.Adj x y) (k : G.Adj x z) : z = y :=
  (degree_eq_one_iff_existsUnique_adj.mp hx).unique k h

theorem parent (hc : G.Connected) (hn : 3 ≤ Fintype.card V) (hx : G.degree x = 1)
    (h : G.Adj x y) : 1 < G.degree y := by
  by_contra! hv
  have hy : G.degree y = 1 :=
    le_antisymm hv (degree_pos_iff_nonempty.mpr ⟨x,h.symm⟩)
  have part {a b : V} (p : G.Walk a b) (ha : a = x ∨ a = y) : b = x ∨ b = y := by
    induction p with
    | nil => exact ha
    | cons hab p ih =>
      apply ih
      rcases ha with rfl|rfl
      · exact Or.inr (unique_adj hx h hab)
      · exact Or.inl (unique_adj hy h.symm hab)
  have sub : univ ⊆ ({x,y} : Finset V) := fun b _ =>
    mem_insert.mpr ((part (hc x b).some (Or.inl rfl)).imp_right mem_singleton.mpr)
  have := card_le_card sub
  rw [card_univ,card_pair h.ne] at this
  omega

omit [DecidableEq V] in
theorem singleton (hx : G.degree x = 1) (h : G.Adj x y) : G.neighborFinset x = {y} := by
  ext u
  rw [mem_neighborFinset,mem_singleton]
  exact ⟨unique_adj hx h,fun he => he.symm ▸ h⟩

theorem other (hy : G.degree y = 2) (h : G.Adj x y) :
    ∃ z, x ≠ z ∧ G.neighborFinset y = {x,z} := by
  rw [← G.card_neighborFinset_eq_degree] at hy
  obtain ⟨v,w,hne,he⟩ := card_eq_two.mp hy
  have hx := (G.mem_neighborFinset y x).mpr h.symm
  rw [he,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl
  · exact ⟨w,hne,he⟩
  · exact ⟨v,hne.symm,he.trans (pair_comm _ _)⟩

end Leaf

namespace Modes
variable (F : Modes (G.adjMatrix ℝ))

theorem eigen_neighbors (u i : V) :
    ∑ v ∈ G.neighborFinset u, F.Q v i = F.energy i * F.Q u i := by
  rw [← G.adjMatrix_mulVec_apply]
  have h := F.power_left u i 1
  rw [pow_one,pow_one] at h
  refine Eq.trans ?_ h
  rw [Matrix.mulVec,dotProduct]
  exact sum_congr rfl fun v _ => by
    change G.adjMatrix ℝ u v * F.Q v i = _
    by_cases h : G.Adj u v
    · simp [SimpleGraph.adjMatrix_apply,h,h.symm]
    · simp [SimpleGraph.adjMatrix_apply,h,show ¬G.Adj v u from fun k => h k.symm]

theorem at_leaf (hx : G.degree x = 1) (h : G.Adj x y) (i : V) :
    F.Q y i = F.energy i * F.Q x i := by
  simpa [Leaf.singleton hx h] using F.eigen_neighbors x i

theorem leaf_nonzero (hr : F.mixing.rank = 2) (hx : G.degree x = 1) (h : G.Adj x y)
    (hy : 1 < G.degree y) (i : V) : F.Q x i ≠ 0 := by
  intro hz
  have hz' : F.Q y i = 0 := by rw [F.at_leaf hx h,hz,mul_zero]
  obtain ⟨v,hv⟩ := F.column_nonzero i
  obtain ⟨t,_,ht⟩ := F.degree_line (show G.degree x ≠ G.degree y by omega) hr v
  have eq := ht (i,i)
  simp only [F.diag_entry,hz,hz',ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,mul_zero,add_zero] at eq
  exact hv (by simpa using eq)

theorem leaf_injective (hs : F.Split) (hr : F.mixing.rank = 2)
    (hx : G.degree x = 1) (h : G.Adj x y) (hy : 1 < G.degree y) :
    Function.Injective F.energy := by
  intro i j he
  by_contra hne
  exact mul_ne_zero (F.leaf_nonzero hr hx h hy i) (F.leaf_nonzero hr hx h hy j)
    (hs i j hne he x)

theorem arm_equation (hr : F.mixing.rank = 2) (hx : G.degree x = 1) (h : G.Adj x y)
    (hy : G.degree y = 2) (hne : x ≠ z) (hz : G.neighborFinset y = {x,z}) (i : V) :
    F.energy i ^ 4 = ((G.degree z : ℝ) + 1)*F.energy i^2 - ((G.degree z : ℝ) - 1) := by
  have hxi := F.leaf_nonzero hr hx h (by omega) i
  have hzi : F.Q z i = (F.energy i ^ 2 - 1) * F.Q x i := by
    have e := F.eigen_neighbors y i
    rw [hz,sum_pair hne,F.at_leaf hx h] at e
    linear_combination e
  obtain ⟨t,ht,he⟩ := F.degree_line (show G.degree x ≠ G.degree y by omega) hr z
  rw [hx,hy,Nat.cast_one,Nat.cast_ofNat] at ht
  have heq := he (i,i)
  rw [F.diag_entry,F.diag_entry,F.diag_entry,hzi,F.at_leaf hx h] at heq
  apply mul_right_cancel₀ (pow_ne_zero 2 hxi)
  rw [ht]
  linear_combination heq

open Polynomial in
theorem arm_bound (hs : F.Split) (hr : F.mixing.rank = 2)
    (hx : G.degree x = 1) (h : G.Adj x y) (hy : G.degree y = 2) :
    Fintype.card V ≤ 4 := by
  have hinj := F.leaf_injective hs hr hx h (by omega)
  obtain ⟨z,hne,hz⟩ := Leaf.other hy h
  let d := (G.degree z : ℝ)
  let q : ℝ[X] := C (d-1) - C (d+1) * X^2
  let p : ℝ[X] := X^4 + q
  have hlt : q.natDegree < ((X : ℝ[X]) ^ 4).natDegree := by
    have hmul : (C (d+1)*X^2).natDegree ≤ (C (d+1)).natDegree + (X^2 : ℝ[X]).natDegree :=
      natDegree_mul_le
    unfold q
    apply lt_of_le_of_lt (natDegree_sub_le _ _)
    rw [natDegree_C,natDegree_X_pow]
    rw [natDegree_C,natDegree_X_pow] at hmul
    omega
  have hd : p.natDegree = 4 := (natDegree_add_eq_left_of_natDegree_lt hlt).trans (natDegree_X_pow 4)
  have hp : p ≠ 0 := by
    intro hh
    simp [hh] at hd
  have hsub : (univ.image F.energy).val ⊆ p.roots := by
    intro r hm
    obtain ⟨i,_,rfl⟩ := mem_image.mp (show r ∈ univ.image F.energy from hm)
    rw [Polynomial.mem_roots hp]
    simp only [Polynomial.IsRoot,p,q,d,Polynomial.eval_add,Polynomial.eval_sub,
      Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
    linear_combination F.arm_equation hr hx h hy hne hz i
  have hle := Polynomial.card_le_degree_of_subset_roots hsub
  rwa [hd,card_image_of_injective _ hinj,card_univ] at hle

end Modes
theorem simple_at_leaf (hc : G.Connected) (hn : 3 ≤ Fintype.card V)
    (hr : (averageMixing G).rank = 2) (hx : G.degree x = 1) :
    (G.adjMatrix ℝ).charpoly.roots.Nodup := by
  let _ := hc.nonempty
  obtain ⟨y,h,_⟩ := degree_eq_one_iff_existsUnique_adj.mp hx
  obtain ⟨D,hs,hd⟩ := (modes (adjacency_hermitian G)).exists_split hr
  rw [D.roots_modes,Multiset.nodup_map_iff_inj_on univ.nodup]
  exact (D.leaf_injective hs hd hx h (Leaf.parent hc hn hx h)).injOn

theorem same_degree_swap (hr : (averageMixing G).rank = 2)
    (hne : G.degree x ≠ G.degree y) {w : V} (hw : G.degree w = G.degree x) :
    WalkSwap (G.adjMatrix ℝ) w x := by
  let _ : Nonempty V := ⟨x⟩
  let F := modes (adjacency_hermitian G)
  obtain ⟨t,ht,h⟩ := F.degree_line hne hr w
  rw [hw] at ht
  have hn : (G.degree x : ℝ) - G.degree y ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  have hz : t = 0 := (mul_eq_zero.mp (show t * ((G.degree x : ℝ) - G.degree y) = 0 by
    linear_combination ht)).resolve_right hn
  apply (F.swap_iff _ _).mpr
  funext l
  simpa [hz,Matrix.row] using h l

namespace Leaf

/-- A polynomial at a third leaf cannot send that vertex to only one
member of a pair of leaves with a common neighbor. -/
theorem no_twins (hr : (averageMixing G).rank = 2)
    {w : V} (hx : G.degree x = 1) (hz : G.degree z = 1)
    (h : G.Adj x y) (k : G.Adj z y) (hy : 1 < G.degree y) (hne : x ≠ z)
    (hw : G.degree w = 1) (hwx : w ≠ x) (hwz : w ≠ z) : False := by
  obtain ⟨c,hc,_⟩ := same_degree_swap hr (show G.degree x ≠ G.degree y by omega) (hw.trans hx.symm)
  have eq (n : ℕ) : (G.adjMatrix ℝ ^ n) x w = (G.adjMatrix ℝ ^ n) z w := by
    cases n with
    | zero => simp [Ne.symm hwx,Ne.symm hwz]
    | succ n =>
      rw [pow_succ',Matrix.mul_apply,Matrix.mul_apply]
      refine sum_congr rfl fun u _ => ?_
      have he : G.Adj x u ↔ G.Adj z u := by
        rw [← G.mem_neighborFinset,← G.mem_neighborFinset,singleton hx h,singleton hz k]
      simp only [SimpleGraph.adjMatrix_apply,he]
  have bad : (1 : Matrix V V ℝ) x x = (1 : Matrix V V ℝ) z x := by
    rw [← hc x,← hc z]
    exact sum_congr rfl fun n _ => by rw [eq]
  simp [Ne.symm hne] at bad

/-- A counting replacement for the longest-path argument. -/
theorem two_arm (ht : G.IsTree) (hn : 3 ≤ Fintype.card V)
    (hr : (averageMixing G).rank = 2) :
    ∃ x y, G.degree x = 1 ∧ G.Adj x y ∧ G.degree y = 2 := by
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let L := univ.filter (fun v => G.degree v = 1)
  let H := univ.filter (fun v => 3 ≤ G.degree v)
  have count : H.card + 2 ≤ L.card := by
    have he := ht.card_edgeFinset
    have hh : ∑ v, (2 + if 3 ≤ G.degree v then 1 else 0) ≤
        ∑ v, (G.degree v + if G.degree v = 1 then 1 else 0) := by
      refine sum_le_sum fun v _ => ?_
      have hp := ht.preconnected.degree_pos_of_nontrivial v
      split_ifs <;> omega
    rw [sum_add_distrib,sum_add_distrib,G.sum_degrees_eq_twice_card_edges,
      ← card_filter,← card_filter,sum_const,card_univ,smul_eq_mul] at hh
    unfold H L
    omega
  choose f hf using (fun v => ht.preconnected.exists_adj_of_nontrivial v)
  by_contra! hno
  have map : Set.MapsTo f ↑L ↑H := by
    intro v hv
    have hl := (mem_filter.mp hv).2
    have hu := parent ht.connected hn hl (hf v)
    have hne := hno v (f v) hl (hf v)
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  obtain ⟨a,ha,b,hb,hab,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (show H.card < L.card by omega) map
  have hp : 0 < H.card := card_pos.mpr ⟨_,map ha⟩
  have hlt : ({a,b} : Finset V).card < L.card := by rw [card_pair hab]; omega
  obtain ⟨w,hw,hne⟩ := exists_mem_notMem_of_card_lt_card hlt
  rw [mem_insert,mem_singleton] at hne
  have ha' := (mem_filter.mp ha).2
  exact no_twins hr ha' (mem_filter.mp hb).2 (hf a) (he.symm ▸ hf b)
    (parent ht.connected hn ha' (hf a)) hab (mem_filter.mp hw).2
    (not_or.mp hne).1 (not_or.mp hne).2

end Leaf

end SpectralMixing
end
