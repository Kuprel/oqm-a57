import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import A57.Sizes.Directions

/-!
# Connectivity as full column rank of an anchored incidence matrix
-/
set_option autoImplicit false
noncomputable section
namespace A57.Sizes
open Finset Matrix
open scoped Classical

open SimpleGraph Module
variable {V : Type*} [DecidableEq V]

def anchored {R : Type*} [Ring R] (o : V) (A : Matrix V V R) : Matrix (V × V) V R :=
  of fun p v => if p.1 = p.2 then (if v = o then 1 else 0) else
    (if v = p.1 then A p.1 p.2 else 0) - (if v = p.2 then A p.1 p.2 else 0)

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (o : V)

theorem anchor_eq (x : V → ℝ) (i j : V) :
    (anchored o (G.adjMatrix ℝ) *ᵥ x) (i,j) =
      if i = j then x o else if G.Adj i j then x i - x j else 0 := by
  by_cases e : i = j
  · simp [mulVec,dotProduct,anchored,e]
  by_cases a : G.Adj i j <;>
    simp [mulVec,dotProduct,anchored,e,SimpleGraph.adjMatrix_apply,a,
      sub_mul,Finset.sum_sub_distrib]

theorem anchor_zero (x : V → ℝ) :
    anchored o (G.adjMatrix ℝ) *ᵥ x = 0 ↔
      x o = 0 ∧ ∀ u v, G.Adj u v → x u = x v := by
  constructor
  · intro h
    refine ⟨by simpa [anchor_eq] using congrFun h (o,o),fun u v e => ?_⟩
    simpa [anchor_eq,e.ne,e,sub_eq_zero] using congrFun h (u,v)
  · rintro ⟨he,h⟩
    funext ⟨i,j⟩
    by_cases a : G.Adj i j
    · simp [anchor_eq,he,h i j a]
    · simp [anchor_eq,he,a]

theorem anchored_rank :
    (anchored o (G.adjMatrix ℝ)).rank = Fintype.card V ↔ G.Connected := by
  let M := anchored o (G.adjMatrix ℝ)
  have h : M.rank = Fintype.card V ↔ ∀ x, M *ᵥ x = 0 → x = 0 := by
    change _ ↔ ∀ x, M.mulVecLin x = 0 → x = 0
    rw [← LinearMap.ker_eq_bot',← Submodule.finrank_eq_zero]
    have hn := M.mulVecLin.finrank_range_add_finrank_ker
    rw [finrank_pi] at hn
    unfold Matrix.rank
    omega
  rw [h]
  constructor
  · intro hh
    let x : V → ℝ := fun v => if G.Reachable o v then 0 else 1
    have hx : x = 0 := by
      apply hh
      refine (anchor_zero G o x).mpr ⟨by simp [x],fun i j e => ?_⟩
      have he : G.Reachable o i ↔ G.Reachable o j :=
        ⟨fun t => t.trans e.reachable,fun t => t.trans e.symm.reachable⟩
      simp only [x,he]
    refine (connected_iff_exists_forall_reachable G).mpr ⟨o,fun v => ?_⟩
    by_contra he
    simpa [x,he] using congrFun hx v
  · intro hc x hx
    obtain ⟨ho,hx⟩ := (anchor_zero G o x).mp hx
    funext v
    have hp := (reachable_iff_reflTransGen o v).mp (hc.preconnected o v)
    change x v = 0
    induction hp with
    | refl => exact ho
    | tail _ e ih => exact (hx _ _ e).symm.trans ih

end A57.Sizes
end
