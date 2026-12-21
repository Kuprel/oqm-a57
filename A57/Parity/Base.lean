import A57.Parity.Cases
import A57.Parity.RootCount

/-!
# Returning to the binary field
-/
set_option autoImplicit false
noncomputable section
namespace A57.Parity
open Finset Matrix
open scoped Classical

open SpectralMixing Polynomial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {K L : Type*} [Field K] [Field L]

omit [DecidableEq V] in
theorem step_back (f : K →+* L) {s p : K} (h : Step G (f s) (f p)) : Step G s p := by
  have he : f ∘ (1 : V → K) = (1 : V → L) := by ext; simp
  have hd : f ∘ (G.adjMatrix K).mulVec 1 = (G.adjMatrix L).mulVec 1 := by
    ext u
    rw [Function.comp_apply,RingHom.map_mulVec,adj_map,he]
  unfold Step at h ⊢
  dsimp only at h ⊢
  funext u
  apply f.injective
  have ht := congrFun h u
  rw [RingHom.map_mulVec,adj_map,hd,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul]
  change _ = f s * (f ∘ (G.adjMatrix K).mulVec 1) u + f p * (f ∘ (1 : V → K)) u
  rw [hd,he]
  exact ht

theorem cases_back (f : K →+* L) (h : Cases G L) : Cases G K := by
  have hp := Polynomial.map_injective _ f.injective
  have he : (G.adjMatrix K).charpoly.map f = (G.adjMatrix L).charpoly := by
    rw [← charpoly_map,adj_map]
  unfold Cases at h ⊢
  dsimp only at h ⊢
  rcases h with ⟨h,s⟩|⟨n,h,s⟩|⟨a,b,ha,hb,hn,ho,h,s⟩|⟨m,hm,h,s⟩
  · left
    exact ⟨hp (by rw [he,Polynomial.map_pow,map_X,h]),step_back f (by simpa using s)⟩
  · right; left
    exact ⟨n,hp (by rw [he,Polynomial.map_pow,Polynomial.map_add,map_X,Polynomial.map_one,h]),
      step_back f (by simpa using s)⟩
  · right; right; left
    exact ⟨a,b,ha,hb,hn,ho,hp (by simp [he,h]), step_back f (by simpa using s)⟩
  · right; right; right
    exact ⟨m,hm,hp (by simp [he,h]),step_back f (by simpa using s)⟩

theorem binary_cases (hr : (timeAverage G).rank ≤ 2) (hn : Nonempty V) : Cases G (ZMod 2) := by
  obtain ⟨K,hK,hp,⟨M⟩⟩ := model G
  exact cases_back (ZMod.castHom (dvd_refl 2) K) (M.cases hr hn)

end A57.Parity
end
