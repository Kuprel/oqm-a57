import A57.Parts.Uniform

/-!
# The cross edges would form a complete bipartite graph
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

namespace Short
variable {X : Finset V} (H : Short D X)
include H

theorem different (hu : u ∈ X) (hy : v ∈ Xᶜ) : G.degree u < G.degree v := by
  have h := H.total_bound hy
  rw [sum_congr rfl (fun _ hx => H.uniform hx hu),sum_const,smul_eq_mul,H.size] at h
  by_contra! hn
  have hh := Nat.mul_le_mul_left Xᶜ.card hn
  nlinarith [H.positive u]

theorem fixed (hu : u ∈ X) (hy : v ∈ Xᶜ)
    (hp : D.Q v i ≠ 0) (he : ∀ y ∈ Xᶜ, D.Q y i = D.Q v i)
    {y : V} (h : y ∈ Xᶜ) :
    D.energy i^2 = ((G.degree v:ℝ) - (block G X y).card) * D.energy i +
      (block G X y).card * (G.degree u:ℝ) := by
  have ht := H.row hy hp he h
  rw [sum_congr (s₁ := block G X y) rfl (fun x hx => congrArg Nat.cast (H.uniform (mem_inter.mp hx).2 hu)),
    sum_const,nsmul_eq_mul] at ht
  exact ht

theorem constant (hy : v ∈ Xᶜ) {y : V} (h : y ∈ Xᶜ) :
    (block G X y).card = (block G X v).card := by
  obtain ⟨u,hu⟩ := H.left
  obtain ⟨i,hp,he⟩ := H.perron hy
  have hv := H.fixed hu hy hp he hy
  have hn : D.energy i - G.degree u ≠ 0 := by
    intro hn
    rw [sub_eq_zero.mp hn] at hv
    have h1 : (0:ℝ) < G.degree u := by exact_mod_cast H.positive u
    have h2 : (G.degree u:ℝ) < G.degree v := by exact_mod_cast H.different hu hy
    nlinarith
  apply Nat.cast_injective (R := ℝ)
  apply mul_right_cancel₀ hn
  linear_combination H.fixed hu hy hp he h - hv

theorem full (hu : u ∈ X) : G.neighborFinset u = Xᶜ := by
  obtain ⟨v,hy⟩ := H.right
  have he := degree_total H.independent
  rw [sum_congr rfl (fun y h => H.constant hy h),
    sum_congr (s₁ := X) rfl (fun x h => H.uniform h hu),sum_const,sum_const,
    smul_eq_mul,smul_eq_mul,H.size,add_mul,one_mul] at he
  have hw : Xᶜ.card ∣ G.degree u :=
    (Nat.dvd_add_right (dvd_mul_right _ _)).mp (by rw [← he]; exact dvd_mul_right _ _)
  refine eq_of_subset_of_card_le (fun y h => H.across hu ((G.mem_neighborFinset _ _).mp h)) ?_
  rw [G.card_neighborFinset_eq_degree]
  exact Nat.le_of_dvd (H.positive u) hw

end Short

end A57.Parts
end
