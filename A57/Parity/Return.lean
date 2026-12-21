import A57.Parity.Recurrence

/-!
# The walk recurrence in the one-root and two-root cases
-/
set_option autoImplicit false
noncomputable section
namespace A57.Parity
open Finset Matrix
open scoped Classical

open SpectralMixing Module Submodule Polynomial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {K : Type*} [Field K]
namespace Model
variable (M : Model G K)

variable (hr : (timeAverage G).rank ≤ 2) [CharP K 2]

omit [DecidableEq V] in
theorem from_direction {x y : K} (h :
    (G.adjMatrix K).mulVec ((G.adjMatrix K).mulVec 1 - x • (1 : V → K)) =
      y • ((G.adjMatrix K).mulVec 1 - x • (1 : V → K))) :
    Step G (x+y) (x*y) := by
  rw [mulVec_sub,mulVec_smul,sub_eq_iff_eq_add] at h
  unfold Step
  dsimp only
  rw [h,smul_sub,sub_eq_add_neg,← neg_smul,CharTwo.neg_eq]
  module

include hr

theorem single_step {i : V} (h : ∀ k, M.z k = M.z i) :
    Step G (0:K) (M.z i ^ 2) := by
  rw [sq,← CharTwo.add_self_eq_zero (M.z i)]
  apply from_direction
  obtain ⟨a,ha⟩ := M.one_value hr i
  rcases eq_or_ne ((G.adjMatrix K).mulVec 1 - M.z i • (1 : V → K)) 0 with he|he
  · rw [he,mulVec_zero,smul_zero]
  · rwa [M.only_value h he ha] at ha

theorem two_step {i j : V} (hij : M.z i ≠ M.z j) :
    Step G (M.z i + M.z j) (M.z i * M.z j) := by
  apply from_direction
  obtain ⟨a,b,ha⟩ := M.expression hr hij M.one_mem
  rw [← ha]
  simp only [mulVec_sub,mulVec_add,mulVec_smul,M.eigen]
  module

end Model

end A57.Parity
end
