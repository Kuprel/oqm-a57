import A57.Parts.Arcs

/-!
# The positive eigenvector equations on both parts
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

theorem entry (he : ∀ y ∈ Xᶜ, D.Q y i = D.Q v i) (hu : u ∈ X) :
    D.energy i * D.Q u i = (G.degree u:ℝ) * D.Q v i :=
  scale (fun _ hx _ h => he _ (H.across hx h)) hu

theorem row (hy : v ∈ Xᶜ) (hp : D.Q v i ≠ 0)
    (he : ∀ y ∈ Xᶜ, D.Q y i = D.Q v i) (hu : u ∈ Xᶜ) :
    D.energy i^2 = ((G.degree v:ℝ) - (block G X u).card) * D.energy i +
      ∑ x ∈ block G X u, (G.degree x:ℝ) := by
  let f (x) := D.energy i * D.Q x i - D.energy i * D.Q v i
  have eq : (∑ x ∈ block G X u, f x) = ∑ x ∈ G.neighborFinset u, f x := by
    refine sum_subset inter_subset_left fun x hx hn => ?_
    have hx' : x ∈ Xᶜ := mem_compl.mpr fun h => hn (mem_inter.mpr ⟨hx,h⟩)
    simp [f,he x hx']
  have hl : (∑ x ∈ block G X u, f x) =
      ∑ x ∈ block G X u, ((G.degree x:ℝ) * D.Q v i - D.energy i * D.Q v i) :=
    sum_congr rfl fun x hx => by unfold f; rw [H.entry he (mem_inter.mp hx).2]
  have h := hl.symm.trans eq
  simp only [f,sum_sub_distrib,sum_const,nsmul_eq_mul,← sum_mul,← mul_sum,
    G.card_neighborFinset_eq_degree,H.common hu hy] at h
  have hn : (∑ x ∈ G.neighborFinset u, D.Q x i) = D.energy i * D.Q v i := by
    rw [neighborFinset_eq_filter,sum_filter,eigen,he u hu]
  rw [hn] at h
  apply mul_right_cancel₀ hp
  linear_combination -h

theorem sum_rows (hy : v ∈ Xᶜ) (hp : D.Q v i ≠ 0)
    (he : ∀ y ∈ Xᶜ, D.Q y i = D.Q v i) :
    (Xᶜ.card:ℝ)*D.energy i^2 =
      (Xᶜ.card * (G.degree v:ℝ) - (∑ x ∈ X, G.degree x : ℕ)) * D.energy i +
      ∑ x ∈ X, (G.degree x:ℝ)^2 := by
  have ht := sum_congr (s₁ := Xᶜ) rfl (fun u hu => H.row hy hp he hu)
  rw [sum_add_distrib,← sum_mul,sum_sub_distrib,sum_const,sum_const,← Nat.cast_sum,
    degree_total H.independent,
    count_across H.independent] at ht
  simpa only [sum_const,nsmul_eq_mul,sq] using ht

end Short

end A57.Parts
end
