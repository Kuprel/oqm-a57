import A57.Parity.Orbit
import A57.Parity.Return

/-!
# The four possible polynomial and walk patterns
-/
set_option autoImplicit false
noncomputable section
namespace A57.Parity
open Finset Matrix
open scoped Classical

open SpectralMixing Polynomial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {K : Type*} [Field K]

def Cases (G : SimpleGraph V) [DecidableRel G.Adj] (K : Type*) [Field K] : Prop :=
  let f := (G.adjMatrix K).charpoly
  let n := Fintype.card V
  (f = X^n ∧ Step G (0:K) 0) ∨
  (Even n ∧ f = (X+1)^n ∧ Step G (0:K) 1) ∨
  (∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a+2*b = n ∧ (a = 1 ∨ Even a) ∧
    f = X^a * (X+1)^(2*b) ∧ Step G (1:K) 0) ∨
  (∃ m : ℕ, n = 4*m ∧ f = (X^2+X+1)^(2*m) ∧ Step G (1:K) 1)

namespace Model
variable (M : Model G K) (hr : (timeAverage G).rank ≤ 2) [CharP K 2] {i j : V}
include hr

theorem one_case (h : ∀ k, M.z k = M.z i) : Cases G K := by
  have hf := M.factors
  have ht := M.trace_zero
  have hs := M.single_step hr h
  obtain ⟨k,hk⟩ := M.square i
  have he := binary (hk.symm.trans (h k))
  have hc : (G.adjMatrix K).charpoly = (X - C (M.z i)) ^ Fintype.card V := by
    rw [hf]
    exact (prod_congr rfl fun k _ => congrArg (fun x => X-C x) (h k)).trans (by
      rw [prod_const,card_univ])
  rcases he with hx|hx
  · left
    rw [hx,map_zero,sub_zero] at hc
    rw [hx,zero_pow (by decide : 2 ≠ 0)] at hs
    exact ⟨hc,hs⟩
  · right; left
    rw [hx,map_one,CharTwo.sub_eq_add] at hc
    rw [hx,one_pow] at hs
    have hz : (Fintype.card V : K) = 0 := by
      have h1 (k : V) : M.z k = 1 := (h k).trans hx
      simpa only [h1,sum_const,card_univ,nsmul_eq_mul,mul_one] using ht
    exact ⟨even_iff_two_dvd.mpr ((CharP.cast_eq_zero_iff K 2 _).mp hz),hc,hs⟩

theorem both_case (hi : M.z i = 0) (hj : M.z j = 1) : Cases G K := by
  have hn : M.z i ≠ M.z j := by rw [hi,hj]; exact zero_ne_one
  obtain ⟨a,b,ha,hb,he,ht,hu,hf⟩ := M.multiplicities hr hn
  rw [hi,hj,mul_zero,mul_one,zero_add,CharP.cast_eq_zero_iff K 2] at ht
  obtain ⟨t,ht⟩ := ht
  subst b
  have hs := M.two_step hr hn
  rw [hi,hj,map_zero,map_one,sub_zero,CharTwo.sub_eq_add] at hf
  rw [hi,hj,zero_add,zero_mul] at hs
  refine Or.inr (Or.inr (Or.inl ⟨a,t,ha,by omega,he,?_,hf,hs⟩))
  by_cases hp : Even a
  · exact Or.inr hp
  have ho : Odd (Fintype.card V) := by
    rw [even_iff_two_dvd] at hp
    rw [← Nat.not_even_iff_odd,even_iff_two_dvd]
    omega
  rcases M.one_direction hr ho hn with h|h
  · exact Or.inl (hu (M.unique hr hn h))
  · exact (one_ne_zero (hj.symm.trans (M.simple_zero hr ho hn.symm h).1)).elim

theorem pair_case (hn : M.z i ≠ M.z j) (hi : M.z i ^ 2 ≠ M.z i) : Cases G K := by
  obtain ⟨m,hm,hf⟩ := M.degree_two hr hn hi
  obtain ⟨_,_,hs,hp⟩ := M.conjugate hr hn hi
  have h := M.two_step hr hn
  rw [hs,hp] at h
  exact Or.inr (Or.inr (Or.inr ⟨m,hm,hf,h⟩))

include M in
theorem cases (hn : Nonempty V) : Cases G K := by
  obtain ⟨i⟩ := hn
  by_cases h : ∀ k, M.z k = M.z i
  · exact M.one_case hr h
  push Not at h
  obtain ⟨j,hj⟩ := h
  by_cases hy : M.z j ^ 2 = M.z j
  · by_cases hx : M.z i ^ 2 = M.z i
    · rcases binary hx with h|h <;> rcases binary hy with g|g
      · exact (hj (g.trans h.symm)).elim
      · exact M.both_case hr h g
      · exact M.both_case hr g h
      · exact (hj (g.trans h.symm)).elim
    · exact M.pair_case hr hj.symm hx
  · exact M.pair_case hr hj hy

end Model

end A57.Parity
end
