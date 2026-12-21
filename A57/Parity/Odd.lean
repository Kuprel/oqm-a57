import A57.Parity.Multiplicity

/-!
# The nonisotropic direction at odd order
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

variable [CharP K 2]
variable (hr : (timeAverage G).rank ≤ 2) (ho : Odd (Fintype.card V)) {i j : V}
    (hij : M.z i ≠ M.z j)

omit [CharP K 2] in
theorem binary {x : K} (h : x^2 = x) : x = 0 ∨ x = 1 := by
  have he : x * (x - 1) = 0 := by rw [mul_sub,← sq,h,mul_one,sub_self]
  exact (mul_eq_zero.mp he).imp_right sub_eq_zero.mp

theorem odd_cast {n : ℕ} (hn : Odd n) : (n:K) = 1 := by
  obtain ⟨k,hk⟩ := hn
  rw [hk,Nat.cast_add,Nat.cast_mul,CharP.cast_eq_zero K 2,zero_mul,zero_add,Nat.cast_one]

include hr ho hij

theorem one_direction :
    M.Q.col i ⬝ᵥ M.Q.col i ≠ 0 ∨ M.Q.col j ⬝ᵥ M.Q.col j ≠ 0 := by
  by_contra! h
  obtain ⟨a,b,he⟩ := M.expression hr hij M.one_mem
  have h1 : (1 : V → K) ⬝ᵥ 1 = 0 := by
    rw [← he]
    have hne : i ≠ j := fun h => hij (congrArg _ h)
    simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
      M.perp hne,M.perp hne.symm,h.1,h.2,smul_zero,add_zero]
  simp [dotProduct,odd_cast ho (K := K)] at h1

theorem simple_zero (hi : M.Q.col i ⬝ᵥ M.Q.col i ≠ 0) :
    M.z i = 0 ∧ M.z j = 1 ∧ (G.adjMatrix K).charpoly = X * (X + 1) ^ (Fintype.card V-1) := by
  obtain ⟨a,b,_,_,hn,ht,hu,hf⟩ := M.multiplicities hr hij
  have ha := hu (M.unique hr hij hi)
  subst a
  have hcast : (b : K) = 0 := (CharP.cast_eq_zero_iff K 2 b).mpr (by
    obtain ⟨k,hk⟩ := ho
    omega)
  rw [hcast,Nat.cast_one,one_mul,zero_mul,add_zero] at ht
  have hne : M.z j ≠ 0 := (ht ▸ hij : 0 ≠ M.z j).symm
  have hj : M.z j = 1 := by
    obtain ⟨k,hk⟩ := M.square j
    rcases M.only hr hij k with he|he
    · exact (pow_ne_zero 2 hne (hk.symm.trans (he.trans ht))).elim
    exact (binary (hk.symm.trans he)).resolve_left hne
  refine ⟨ht,hj,?_⟩
  rw [hf,ht,hj,map_zero,sub_zero,pow_one,map_one,CharTwo.sub_eq_add,
    show Fintype.card V-1 = b by omega]

theorem odd_pair : (G.adjMatrix K).charpoly = X * (X + 1) ^ (Fintype.card V-1) := by
  rcases M.one_direction hr ho hij with h|h
  · exact (M.simple_zero hr ho hij h).2.2
  · exact (M.simple_zero hr ho hij.symm h).2.2

end Model

end A57.Parity
end
