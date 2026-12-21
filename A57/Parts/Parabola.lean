import A57.Parts.Mass

/-!
# Perron coordinates on the neighbors of a single state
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

theorem scale (ha : ∀ u ∈ X, ∀ v, G.Adj u v → D.Q v i = D.Q j i) (hu : u ∈ X) :
    D.energy i * D.Q u i = (G.degree u:ℝ) * D.Q j i := by
  rw [← eigen,← G.card_neighborFinset_eq_degree,← nsmul_eq_mul,← sum_const,
    neighborFinset_eq_filter,sum_filter]
  exact sum_congr rfl fun v _ => by
    by_cases e : G.Adj u v
    · rw [if_pos e,if_pos e,ha u hu v e]
    · rw [if_neg e,if_neg e]

theorem secant {a b c t : ℝ} (hab : a ≠ b)
    (hl : c = (1-t)*a + t*b) (hs : c^2 = (1-t)*a^2 + t*b^2) : t = 0 ∨ t = 1 := by
  have h : t * (t-1) * (a-b)^2 = 0 := by
    rw [hl] at hs
    linear_combination hs
  have ht := (mul_eq_zero.mp h).resolve_right (pow_ne_zero 2 (sub_ne_zero.mpr hab))
  rwa [mul_eq_zero,sub_eq_zero] at ht

theorem two_degrees (hr : D.mixing.rank = 2)
    (ha : ∀ u ∈ X, ∀ v, G.Adj u v → D.Q v i = D.Q j i) (hn : D.Q j i ≠ 0)
    {a b : V} (ha' : a ∈ X) (hb' : b ∈ X) (hab : G.degree a ≠ G.degree b)
    (hu : u ∈ X) : G.degree u = G.degree a ∨ G.degree u = G.degree b := by
  obtain ⟨t,ht,h⟩ := D.degree_line hab hr u
  have hs : (G.degree u:ℝ)^2 = (1-t)*(G.degree a:ℝ)^2 + t*(G.degree b:ℝ)^2 := by
    have he := h (i,i)
    simp only [D.diag_entry] at he
    apply mul_right_cancel₀ (pow_ne_zero 2 hn)
    rw [add_mul,mul_assoc (1-t),mul_assoc t,← mul_pow,← mul_pow,← mul_pow,
      ← scale ha hu,← scale ha ha',← scale ha hb',mul_pow,mul_pow,mul_pow,he]
    ring
  rcases secant (by exact_mod_cast hab) ht hs with rfl|rfl
  · left
    simpa using ht
  · right
    simpa using ht

theorem constant_perron (hc : G.Connected)
    (h : ∀ u ∈ Xᶜ, ∀ v ∈ Xᶜ, D.feature.row u = D.feature.row v) :
    ∃ i, (∀ u, D.Q u i ≠ 0) ∧ ∀ u ∈ Xᶜ, ∀ v ∈ Xᶜ, D.Q u i = D.Q v i := by
  obtain ⟨i,hi⟩ := D.connected_column hc
  refine ⟨i,fun u => left_ne_zero_of_mul (hi u u).ne',fun u hu v hv => ?_⟩
  have he : D.Q u i ^ 2 = D.Q v i ^ 2 := by
    rw [← D.diag_entry,← D.diag_entry]
    exact congrFun (h u hu v hv) (i,i)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with hh|hh
  · exact hh
  · have h1 := hi u v
    rw [hh,neg_mul] at h1
    linarith [hi v v]

end A57.Parts
end
