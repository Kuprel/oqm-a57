import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Set.Pairwise.Basic
import Mathlib.Tactic.Push
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Perpendicular sums in a marked integral lattice

No graph structure is used in this file. The lattice has integral squared
lengths, and the mark c satisfies 2 <c,x> ≤ <x,x> on the lattice. Store
twice c as "mark". The shortest-vector condition compares all vectors of
one residue class modulo twice the lattice, except the two signs.
-/

set_option autoImplicit false
noncomputable section
namespace A57
open Finset
open scoped Classical
variable {I : Type*} [Fintype I]

structure Marked (I : Type*) [Fintype I] where
  lattice : AddSubgroup (I → ℝ)
  mark : I → ℝ
  integral : ∀ x ∈ lattice, ∃ n : ℕ, x ⬝ᵥ x = (n : ℝ)
  support : ∀ x ∈ lattice, mark ⬝ᵥ x ≤ x ⬝ᵥ x

namespace Marked
variable (D : Marked I)

def Nearest (x : I → ℝ) : Prop :=
  x ∈ D.lattice ∧ D.mark ⬝ᵥ x = x ⬝ᵥ x

/-- ±x are the only shortest vectors in x + 2 L. -/
def Leader (x : I → ℝ) : Prop :=
  x ≠ 0 ∧ ∀ y ∈ D.lattice, y ≠ 0 → y ≠ x →
    x ⬝ᵥ x < (x - (y+y)) ⬝ᵥ (x - (y+y))

def Atom (x : I → ℝ) : Prop := D.Nearest x ∧ D.Leader x

def Clique (s : Finset (I → ℝ)) : Prop :=
  (∀ x ∈ s, D.Atom x) ∧ (↑s : Set (I → ℝ)).Pairwise (fun x y => x ⬝ᵥ y = 0)

def Built (x : I → ℝ) : Prop :=
  ∃ s : Finset (I → ℝ), D.Clique s ∧ ∑ y ∈ s, y = x

variable {D} {x y : I → ℝ}

private theorem pos (h : x ≠ 0) : 0 < x ⬝ᵥ x :=
  lt_of_le_of_ne (sum_nonneg fun i _ => mul_self_nonneg (x i))
    (fun he => h (dotProduct_self_eq_zero.mp he.symm))

theorem Nearest.nonneg (hx : D.Nearest x) (hy : D.Nearest y) : 0 ≤ x ⬝ᵥ y := by
  have ha := D.support _ (D.lattice.add_mem hx.1 hy.1)
  rw [dotProduct_add,hx.2,hy.2,add_dotProduct,dotProduct_add,dotProduct_add,
    dotProduct_comm y x] at ha
  linarith

theorem Nearest.add (hx : D.Nearest x) (hy : D.Nearest y) (h : x ⬝ᵥ y = 0) :
    D.Nearest (x+y) := by
  refine ⟨D.lattice.add_mem hx.1 hy.1, ?_⟩
  rw [dotProduct_add,hx.2,hy.2,add_dotProduct,dotProduct_add,dotProduct_add,
    dotProduct_comm y x,h,add_zero,zero_add]

theorem Nearest.split (hx : D.Nearest x) (hne : x ≠ 0) (hn : ¬ D.Leader x) :
    ∃ a b : I → ℝ, D.Nearest a ∧ D.Nearest b ∧ a ⬝ᵥ b = 0 ∧
      a + b = x ∧ a ⬝ᵥ a < x ⬝ᵥ x ∧ b ⬝ᵥ b < x ⬝ᵥ x := by
  have fail : ¬ ∀ y ∈ D.lattice, y ≠ 0 → y ≠ x →
      x ⬝ᵥ x < (x - (y+y)) ⬝ᵥ (x - (y+y)) := fun h => hn ⟨hne,h⟩
  push Not at fail
  obtain ⟨a,ha,ha0,hax,h⟩ := fail
  let b := x-a
  have hb : b ∈ D.lattice := D.lattice.sub_mem hx.1 ha
  have hb0 : b ≠ 0 := sub_ne_zero.mpr (Ne.symm hax)
  have hab : a+b = x := add_sub_cancel _ _
  have hs : x-(a+a) = b-a := sub_add_eq_sub_sub _ _ _
  have h1 := D.support _ ha
  have h2 := D.support _ hb
  have h3 := hx.2
  rw [hs,← hab] at h
  rw [← hab] at h3
  simp only [add_dotProduct,sub_dotProduct,dotProduct_add,dotProduct_sub,
    dotProduct_comm b a] at h h3
  have h4 : a ⬝ᵥ b = 0 := by linarith
  refine ⟨a,b,⟨ha,by linarith⟩,⟨hb,by linarith⟩,h4,hab,?_⟩
  rw [← hab,add_dotProduct,dotProduct_add,dotProduct_add,dotProduct_comm b a,h4,
    add_zero,zero_add]
  exact ⟨lt_add_of_pos_right _ (pos hb0), lt_add_of_pos_left _ (pos ha0)⟩

theorem Built.add (hx : D.Built x) (hy : D.Built y) (h : x ⬝ᵥ y = 0) :
    D.Built (x+y) := by
  obtain ⟨s,hs,rfl⟩ := hx
  obtain ⟨t,ht,rfl⟩ := hy
  rw [sum_dotProduct] at h
  simp only [dotProduct_sum] at h
  have nn (a) (ha : a ∈ s) (b) (hb : b ∈ t) : 0 ≤ a ⬝ᵥ b :=
    (hs.1 a ha).1.nonneg (ht.1 b hb).1
  have cross (a) (ha : a ∈ s) (b) (hb : b ∈ t) : a ⬝ᵥ b = 0 :=
    (sum_eq_zero_iff_of_nonneg (nn a ha)).mp
      ((sum_eq_zero_iff_of_nonneg (fun i hi => sum_nonneg (nn i hi))).mp h a ha) b hb
  have disjoint : Disjoint s t := disjoint_left.mpr fun {a} ha hb =>
    (hs.1 a ha).2.1 (dotProduct_self_eq_zero.mp (cross a ha a hb))
  refine ⟨s ∪ t,⟨?_,?_⟩,sum_union disjoint⟩
  · intro a ha
    exact (mem_union.mp ha).elim (hs.1 a) (ht.1 a)
  · rw [coe_union, Set.pairwise_union]
    exact ⟨hs.2,ht.2,fun a ha b hb _ =>
      ⟨cross a ha b hb, (dotProduct_comm b a).trans (cross a ha b hb)⟩⟩

theorem Nearest.built (hx : D.Nearest x) : D.Built x := by
  obtain ⟨n,hn⟩ := D.integral x hx.1
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases he : x = 0
    · subst x
      exact ⟨∅, by simp [Clique], by simp⟩
    by_cases hl : D.Leader x
    · exact ⟨{x}, ⟨by simpa [Atom] using And.intro hx hl, by simp⟩, by simp⟩
    obtain ⟨a,b,ha,hb,horth,heq,h₁,h₂⟩ := hx.split he hl
    obtain ⟨i,hi⟩ := D.integral a ha.1
    obtain ⟨j,hj⟩ := D.integral b hb.1
    rw [hi,hn] at h₁
    rw [hj,hn] at h₂
    rw [← heq]
    exact (ih i (Nat.cast_lt.mp h₁) ha hi).add (ih j (Nat.cast_lt.mp h₂) hb hj) horth

theorem Built.nearest (hb : D.Built x) : D.Nearest x := by
  obtain ⟨s,hs,rfl⟩ := hb
  induction s using Finset.induction_on with
  | empty => simp [Nearest]
  | @insert a s ha ih =>
    rw [sum_insert ha]
    have hsub : (↑s : Set (I → ℝ)) ⊆ ↑(insert a s) :=
      fun _ hm => mem_insert_of_mem hm
    have hc : D.Clique s := ⟨fun x hx => hs.1 _ (mem_insert_of_mem hx), hs.2.mono hsub⟩
    apply (hs.1 a (mem_insert_self a s)).1.add (ih hc)
    rw [dotProduct_sum]
    refine sum_eq_zero fun b hb => hs.2 (mem_insert_self _ _) (mem_insert_of_mem hb) ?_
    exact fun he => ha (he.symm ▸ hb)

theorem assembly : D.Built x ↔ D.Nearest x := ⟨Built.nearest, Nearest.built⟩

end Marked
end A57
end
