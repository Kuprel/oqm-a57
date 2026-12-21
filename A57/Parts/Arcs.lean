import A57.Parts.Filled

/-!
# Two sums over the cut, counted from the complement
-/
set_option autoImplicit false
noncomputable section
namespace A57.Parts
open Finset Matrix
open scoped Classical

open SpectralMixing SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : Modes (G.adjMatrix ℝ)}
  {Y : Finset V} {i j u v : V}

variable {X : Finset V}

def block (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (y : V) :=
  G.neighborFinset y ∩ X

theorem count_across (hi : G.IsIndepSet X) (f : V → ℝ) :
    (∑ y ∈ Xᶜ, ∑ x ∈ block G X y, f x) = ∑ x ∈ X, G.degree x * f x := by
  have h (y) : (∑ x ∈ block G X y, f x) = ∑ x ∈ X, if G.Adj y x then f x else 0 := by
    rw [← sum_filter]
    have eq : block G X y = X.filter (G.Adj y) := by
      ext x
      simp [block,and_comm]
    rw [eq]
  simp only [h]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  have he : (Xᶜ.filter (fun y => G.Adj y x)) = G.neighborFinset x := by
    ext y
    rw [mem_filter,G.mem_neighborFinset]
    exact ⟨fun h => h.2.symm,fun e => ⟨disjoint_near hi (reach hx e),e.symm⟩⟩
  rw [← sum_filter,he,sum_const,nsmul_eq_mul,G.card_neighborFinset_eq_degree]

theorem degree_total (hi : G.IsIndepSet X) :
    (∑ y ∈ Xᶜ, (block G X y).card) = ∑ x ∈ X, G.degree x := by
  have h := count_across hi (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  exact_mod_cast h

namespace Short
variable (H : Short D X)
include H

theorem upper (hu : u ∈ X) : G.degree u ≤ Xᶜ.card := by
  rw [← G.card_neighborFinset_eq_degree]
  exact card_le_card fun v hv => H.across hu ((G.mem_neighborFinset _ _).mp hv)

theorem total_bound (hy : v ∈ Xᶜ) :
    (∑ x ∈ X, G.degree x) ≤ Xᶜ.card * G.degree v := by
  have h := degree_sum G X
  rw [H.all] at h
  refine h.trans_eq ?_
  rw [← smul_eq_mul,← sum_const]
  exact sum_congr rfl fun _ hu => H.common hu hy

theorem perron (hy : v ∈ Xᶜ) :
    ∃ i, D.Q v i ≠ 0 ∧ ∀ y ∈ Xᶜ, D.Q y i = D.Q v i := by
  obtain ⟨i,hp,he⟩ := constant_perron H.conn (fun _ hu _ hw => H.same hu hw)
  exact ⟨i,hp v,fun y hh => he y hh v hy⟩

end Short

end A57.Parts
end
