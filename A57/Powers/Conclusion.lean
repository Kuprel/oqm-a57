import A57.Powers.Seeds
import A57.TwoLayer.Actual

/-!
# The two degrees give exactly the two equally large state classes

The shared proof supplies connectivity, the spectrum and the walk.
Only the values of the degrees need a separate calculation.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Powers
open TwoLayer
open scoped Classical

def Achieved (N d : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V), Fintype.card V = N ∧
    ∃ G : SimpleGraph V, G.Connected ∧
      (∀ u, G.degree u = d ∨ G.degree u = d+1) ∧
      (∃ u, G.degree u = d) ∧ (∃ v, G.degree v = d+1) ∧
      Realization G N

variable {n : ℕ}

theorem degree {X : Type} [Fintype X] [DecidableEq X] (P : Board X)
    (hs : P.a P.F.origin + P.b P.F.origin = low n) (hd : P.h P.F.origin = 1)
    (x : Board.Vertex X) : P.graph.degree x = (low n).toNat + x.2.val := by
  have he (u : Board.Vertex X) : (P.graph.degree u:ℤ) = low n + u.2.val := by
    have hh := P.valency u
    rw [hd,Int.cast_one,mul_one,← Int.cast_add,hs] at hh
    exact_mod_cast hh
  have hz : (P.graph.degree (P.F.origin,0):ℤ) = low n := by
    simpa using he (P.F.origin,0)
  have := he x
  omega

theorem Ready.achieved (h : Ready n) : Achieved (2^(n+1)) (low n).toNat ∧
    0 < Sizes.number (2^(n+1)) 2 := by
  obtain ⟨X,_,_,P,hc,hs,hd⟩ := h
  rw [pow_succ,← hc]
  refine ⟨?_,P.actual.2⟩
  refine ⟨Board.Vertex X,inferInstance,inferInstance,Board.vertices X,P.graph,
    P.connected,?_,⟨(P.F.origin,0),?_⟩,⟨(P.F.origin,1),?_⟩,P.realization⟩
  · intro u
    rw [degree P hs hd]
    have := u.2.isLt
    change u.2.val < 2 at this
    omega
  · rw [degree P hs hd]; rfl
  · rw [degree P hs hd]; rfl

end A57.Powers
end
