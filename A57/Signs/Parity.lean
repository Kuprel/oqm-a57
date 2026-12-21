import A57.Signs.Rows

/-!
# At most two copies of each odd square

A repeated energy gives a supported column on each side. Modulo two
the signed block is scalar. Substitution of an integer root in its
quadratic proves that all integer roots then have the same parity.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Signs
open Matrix Finset SpectralMixing A57.Order
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : Modes (G.adjMatrix ℝ)}

theorem same_value {a b : ℤ} (h : cost a = cost b) (hp : Even (a-b)) : a = b := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with he|he
  · exact Int.cast_injective (α := ℝ) (by linarith)
  · have hz : (a : ℝ)+b = -1 := by linarith
    have he : a+b = -1 := by exact_mod_cast hz
    rw [Int.even_iff] at hp
    omega

namespace Sides
variable (S : Sides D)

theorem supported_parity {i : V} {b : Bool} (h : S.amp i (!b) = 0) (j : V) :
    Even (S.block j b b - S.block i b b) ∧ Even (S.block j (!b) b) := by
  have hc := S.parity j i (S.rep (!b)) b
  change Even (S.block j (!b) b - S.block i (!b) b) at hc
  rw [(S.internal i b h).2,sub_zero] at hc
  exact ⟨S.parity j i _ _,hc⟩

theorem supports {i j : V} (hne : i ≠ j) (he : D.energy i = D.energy j) (b : Bool) :
    ∃ k, D.energy i = D.energy k ∧ S.amp k (!b) = 0 := by
  rcases mul_eq_zero.mp (S.split i j hne he (S.rep (!b))) with h|h
  · exact ⟨i,rfl,h⟩
  · exact ⟨j,he,h⟩

include S in
theorem same_parity {i j : V} (hne : i ≠ j) (he : D.energy i = D.energy j) :
    ∃ m : ℤ, ∀ k z, D.energy k = (z : ℤ) → Even (z-m) := by
  obtain ⟨u,hu,ha⟩ := S.supports hne he false
  obtain ⟨v,hv,hb⟩ := S.supports hne he true
  have e : S.block u false false = S.block v true true := by
    apply Int.cast_injective (α := ℝ)
    rw [← (S.internal u false ha).1,← (S.internal v true hb).1,← hu,← hv]
  refine ⟨S.block u false false,?_⟩
  intro k z hz
  obtain ⟨hx,hc⟩ := S.supported_parity ha k
  obtain ⟨hy,_⟩ := S.supported_parity hb k
  rw [← e] at hy
  have hf : (z - S.block k false false) * (z - S.block k true true) =
      S.block k false true * S.block k true false := by
    apply Int.cast_injective (α := ℝ)
    push_cast
    rw [← hz,S.quadratic]
  have hg : Even ((z - S.block k false false) * (z - S.block k true true)) := by
    rw [hf,Int.even_mul]
    exact Or.inr hc
  rw [Int.even_mul] at hg
  simp only [Int.even_iff] at hx hy hg ⊢
  omega

include S in
theorem colors :
    ∃ P : V → Prop, ∀ i j, whole (D.energy i) → whole (D.energy j) →
      cost (D.energy i) = cost (D.energy j) → (P i ↔ P j) → i = j := by
  by_cases simple : Function.Injective D.energy
  · refine ⟨fun i => 0 ≤ 2*D.energy i+1,fun i j _ _ he hp => simple ?_⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
    · linarith
    · by_cases hi : 0 ≤ 2*D.energy i+1
      · linarith [hp.mp hi]
      · linarith [mt hp.mpr hi]
  · unfold Function.Injective at simple
    push Not at simple
    obtain ⟨x,y,he,hne⟩ := simple
    obtain ⟨m,hm⟩ := S.same_parity hne he
    refine ⟨fun i => S.amp i false = 0,?_⟩
    rintro i j ⟨a,ha⟩ ⟨b,hb⟩ hc hp
    rw [ha,hb] at hc
    have h : D.energy i = D.energy j := by
      rw [ha,hb,same_value hc (by simpa using (hm i a ha).sub (hm j b hb))]
    by_contra hn
    have hz : S.amp i false = 0 := by
      rcases mul_eq_zero.mp (S.split i j hn h (S.rep false)) with hi|hj
      · exact hi
      · exact hp.mpr hj
    have hi := (S.nonzero i).resolve_left (not_not.mpr hz)
    have hj := (S.nonzero j).resolve_left (not_not.mpr (hp.mp hz))
    exact mul_ne_zero hi hj (S.split i j hn h (S.rep true))

end Sides
end A57.Signs
end
