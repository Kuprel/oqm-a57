import A57.Parity.Plane

/-!
# The multiplicities of a pair of roots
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

variable (hr : (timeAverage G).rank ≤ 2) {i j : V} (hij : M.z i ≠ M.z j)
include hr hij

theorem multiplicities :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a+b = Fintype.card V ∧
      (a:K)*M.z i + (b:K)*M.z j = 0 ∧
      ((∀ l, M.z l = M.z i → l = i) → a = 1) ∧
      (G.adjMatrix K).charpoly = (X - C (M.z i)) ^ a * (X - C (M.z j)) ^ b := by
  let F := univ.filter (fun k => M.z k = M.z i)
  let H := univ.filter (fun k => ¬ M.z k = M.z i)
  have hf : i ∈ F := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have hh : j ∈ H := mem_filter.mpr ⟨mem_univ _,hij.symm⟩
  have first (k) (hk : k ∈ F) : M.z k = M.z i := (mem_filter.mp hk).2
  have last (k) (hk : k ∈ H) : M.z k = M.z j :=
    (M.only hr hij k).resolve_left (mem_filter.mp hk).2
  refine ⟨F.card,H.card,card_pos.mpr ⟨i,hf⟩,card_pos.mpr ⟨j,hh⟩,?_,?_,?_,?_⟩
  · exact (card_filter_add_card_filter_not _).trans card_univ
  · have h : (∑ k ∈ F, M.z k) + (∑ k ∈ H, M.z k) = 0 :=
      (sum_filter_add_sum_filter_not _ _ _).trans M.trace_zero
    rw [sum_congr rfl first,sum_congr rfl last,sum_const,sum_const,nsmul_eq_mul,
      nsmul_eq_mul] at h
    exact h
  · intro h
    exact card_eq_one.mpr ⟨i,eq_singleton_iff_unique_mem.mpr ⟨hf,fun k hk => h k (first k hk)⟩⟩
  · refine M.factors.trans ?_
    rw [← prod_filter_mul_prod_filter_not _ (fun k => M.z k = M.z i)]
    congr 1
    · refine Eq.trans ?_ (prod_const (s := F) (X - C (M.z i)))
      exact prod_congr rfl fun k hk => by rw [first k hk]
    · refine Eq.trans ?_ (prod_const (s := H) (X - C (M.z j)))
      exact prod_congr rfl fun k hk => by rw [last k hk]

end Model

end A57.Parity
end
