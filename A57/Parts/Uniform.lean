import A57.Parts.Account
import A57.Parts.Excess

/-!
# The independent set has constant degree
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

theorem interpolate (hp : D.Q v i ≠ 0) (he : ∀ y ∈ Xᶜ, D.Q y i = D.Q v i)
    {a b : V} (ha : a ∈ X) (hb : b ∈ X) (hne : G.degree a ≠ G.degree b) :
    D.energy i^2 = ((G.degree a:ℝ)+G.degree b)*G.degree v -
      (G.degree a:ℝ)*G.degree b := by
  obtain ⟨t,ht,h⟩ := D.degree_line hne H.rank v
  have hh := h (i,i)
  simp only [D.diag_entry] at hh
  have h2 : D.energy i^2 = (1-t)*(G.degree a:ℝ)^2 + t*(G.degree b:ℝ)^2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hp)
    rw [add_mul,mul_assoc (1-t),mul_assoc t,← mul_pow (G.degree a:ℝ),← mul_pow (G.degree b:ℝ),
      ← H.entry he ha,← H.entry he hb,mul_pow,mul_pow]
    linear_combination (D.energy i)^2 * hh
  rw [h2,ht]
  ring

theorem impossible_pair {a b : V} (ha : a ∈ X) (hb : b ∈ X)
    (hlt : G.degree a < G.degree b) : False := by
  obtain ⟨v,hy⟩ := H.right
  obtain ⟨i,hp,he⟩ := H.perron hy
  have pair (x) (hx : x ∈ X) : G.degree x = G.degree a ∨ G.degree x = G.degree b :=
    two_degrees H.rank (fun _ hu _ e => he _ (H.across hu e)) hp ha hb hlt.ne hx
  have hs : ∑ x ∈ X, G.degree x ≤ (Xᶜ.card+1) * G.degree b := by
    rw [← H.size,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun x hx => (pair x hx).elim (fun h => h.le.trans hlt.le) Eq.le
  have hh := H.interpolate hp he ha hb hlt.ne
  have hq : (∑ x ∈ X, (G.degree x:ℝ)^2) =
      ∑ x ∈ X, (((G.degree a:ℝ)+G.degree b)*G.degree x -
        (G.degree a:ℝ)*G.degree b) := by
    refine sum_congr rfl fun x hx => ?_
    rcases pair x hx with h|h <;> rw [h] <;> ring
  rw [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,H.size,Nat.cast_add,Nat.cast_one,
    ← Nat.cast_sum] at hq
  apply no_excess (H.positive a) (H.positive b) (H.upper hb) (H.total_bound hy) hs hh
  have hs' := H.sum_rows hy hp he
  rw [hq,hh] at hs'
  linear_combination -hs'

theorem uniform (hu : u ∈ X) (hv : v ∈ X) : G.degree u = G.degree v := by
  rcases lt_trichotomy (G.degree u) (G.degree v) with h|h|h
  · exact (H.impossible_pair hu hv h).elim
  · exact h
  · exact (H.impossible_pair hv hu h).elim

end Short

end A57.Parts
end
