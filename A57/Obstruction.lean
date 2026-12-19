import A57.RootInverse

/-!
# A coefficient obstruction on the atoms

Use one variable for each atom. Expand a product of linear forms. Replace
all positive powers by the first power, discard nonclique monomials and
collect like terms. The coefficients can be defined directly by products
over maps, without matrices of graphs, evaluations at clique sums, or
any edge choices. Nonzero reduction characterizes occurrence.
-/

set_option autoImplicit false
noncomputable section
namespace A57
open Matrix Finset
open scoped Classical

namespace Reduction
variable {I J : Type*} [Fintype J] [DecidableEq J] [DecidableEq I]
    (w : J → I → ℝ) (s : Finset I)

def coefficient : ℝ :=
  ∑ f ∈ (Fintype.piFinset fun _ : J => s).filter (fun f => univ.image f = s),
    ∏ j, w j (f j)

def evaluate : ℝ := ∏ j, ∑ i ∈ s, w j i

theorem expansion : evaluate w s = ∑ t ∈ s.powerset, coefficient w t := by
  let g := fun f : J → I => univ.image f
  have h : ∀ f ∈ Fintype.piFinset (fun _ : J => s), g f ∈ s.powerset := by
    intro f hf
    exact mem_powerset.mpr (image_subset_iff.mpr fun j _ => Fintype.mem_piFinset.mp hf j)
  rw [evaluate,Finset.prod_univ_sum (fun _ : J => s) w,
    ← sum_fiberwise_of_maps_to h (fun f : J → I => ∏ j, w j (f j))]
  refine sum_congr rfl fun t ht => ?_
  unfold coefficient
  refine sum_congr ?_ fun _ _ => rfl
  ext f
  simp only [mem_filter,Fintype.mem_piFinset,g]
  constructor
  · rintro ⟨_,rfl⟩
    exact ⟨fun j => mem_image_of_mem f (mem_univ j),rfl⟩
  · exact fun h => ⟨fun j => mem_powerset.mp ht (h.1 j),h.2⟩

theorem coefficient_zero (h : ∀ t ⊆ s, evaluate w t = 0) : coefficient w s = 0 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have hz := h s (Subset.refl _)
    rw [expansion, sum_eq_single_of_mem s (mem_powerset.mpr (Subset.refl _))] at hz
    · exact hz
    · intro t ht hn
      have ts := mem_powerset.mp ht
      exact ih t ⟨ts,fun hst => hn (Finset.Subset.antisymm ts hst)⟩ (fun u hu => h u (hu.trans ts))

theorem nonzero (allowed : Finset I → Prop)
    (closed : ∀ s t, allowed s → t ⊆ s → allowed t) :
    (∃ s, allowed s ∧ coefficient w s ≠ 0) ↔
      ∃ s, allowed s ∧ evaluate w s ≠ 0 := by
  constructor
  · rintro ⟨t,ht,hc⟩
    by_contra! none
    exact hc (coefficient_zero w t (fun s hs => none s (closed t s ht hs)))
  · rintro ⟨t,ht,he⟩
    rw [expansion] at he
    obtain ⟨s,hs,hn⟩ := exists_ne_zero_of_sum_ne_zero he
    exact ⟨s,closed t s ht (mem_powerset.mp hs),hn⟩

end Reduction

namespace Marked
variable {V J : Type*} [Fintype V] [Fintype J] [DecidableEq J]
    (D : Marked V) (w : J → (V → ℝ) → ℝ)

def Nonzero : Prop := ∃ s, D.Clique s ∧ Reduction.coefficient w s ≠ 0

theorem reduction :
    D.Nonzero w ↔ ∃ s, D.Clique s ∧ Reduction.evaluate w s ≠ 0 := by
  apply Reduction.nonzero
  intro s t hs ht
  exact ⟨fun a ha => hs.1 _ (ht ha),hs.2.mono (fun _ h => ht h)⟩

end Marked

namespace Order
open SpectralMixing
variable {V : Type*} [Fintype V] [DecidableEq V] (Q : Matrix V V ℝ)

def visible : Finset (V × V) :=
  univ.filter fun p => p.1 ≠ p.2 ∧ ∃ u, Q u p.1 * Q u p.2 ≠ 0

def difference (j : ↥(visible Q)) (x : V → ℝ) : ℝ := x j.val.1 - x j.val.2

theorem separates (s : Finset (V → ℝ)) :
    Reduction.evaluate (difference Q) s ≠ 0 ↔ collision Q (∑ a ∈ s, a) ≠ 0 := by
  rw [collision_iff,Reduction.evaluate,prod_ne_zero_iff]
  simp only [difference,sum_sub_distrib,Finset.sum_apply]
  constructor
  · intro h i j hh he u
    by_contra hn
    let p : ↥(visible Q) :=
      ⟨(i,j),mem_filter.mpr ⟨mem_univ _,hh,u,hn⟩⟩
    exact h p (mem_univ _) (sub_eq_zero.mpr he)
  · intro h p _
    obtain ⟨_,hne,u,hu⟩ := mem_filter.mp p.property
    exact fun eq => hu (h _ _ hne (sub_eq_zero.mp eq) u)

variable (hq : Qᵀ * Q = 1)

/-- Read off productivity from the coefficients of a product on the
perpendicularity complex. This statement mentions a graph only on the right. -/
theorem coefficient_test :
    Shape Q ∧ (geometry hq).Nonzero (difference Q) ↔
      ∃ (G : SimpleGraph V) (D : Modes (G.adjMatrix ℝ)),
        G.Connected ∧ (timeAverage G).rank = 2 ∧ D.Split ∧ D.Q = Q := by
  rw [← occurrence Q hq,Marked.reduction]
  simp only [Certificate,separates]

end Order
end A57
end
