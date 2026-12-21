import A57.Parity.Base

/-!
# Binary restrictions on the adjacency and the order

The lower bound counts different roots over the algebraic closure.
For rank at most two the pattern table also constrains multiplicities
and the first two walk vectors. No simplicity hypothesis is needed.
-/
set_option autoImplicit false
noncomputable section
namespace A57
open SpectralMixing Polynomial Parity Matrix
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem binary_rank (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.adjMatrix (AlgebraicClosure (ZMod 2))).charpoly.roots.toFinset.card ≤
      (timeAverage G).rank :=
  Parity.absolute G

theorem binary_obstruction (hc : G.Connected) (hr : (timeAverage G).rank = 2) :
    Parity.Cases G (ZMod 2) :=
  binary_cases hr.le hc.nonempty

theorem odd_spectrum (hc : G.Connected) (hr : (timeAverage G).rank = 2)
    (ho : Odd (Fintype.card V)) :
    let A := G.adjMatrix (ZMod 2)
    let n := Fintype.card V
    let d := A.mulVec 1
    (A.charpoly = X^n ∧ A.mulVec d = 0) ∨
    (A.charpoly = X * (X+1)^(n-1) ∧ A.mulVec d = d) := by
  have h := binary_obstruction hc hr
  have he : ¬ Even (Fintype.card V) := Nat.not_even_iff_odd.mpr ho
  have h2 := mt even_iff_two_dvd.mpr he
  unfold Cases Step at h
  dsimp only at h ⊢
  rcases h with ⟨hf,hs⟩|⟨hn,_⟩|⟨a,b,_,_,hn,hp,hf,hs⟩|⟨m,hm,_⟩
  · exact Or.inl ⟨hf,by simpa using hs⟩
  · exact (he hn).elim
  · have ha : a = 1 := hp.resolve_right (fun h => by
      have := h.two_dvd
      omega)
    rw [ha,pow_one] at hf
    rw [show Fintype.card V - 1 = 2*b by omega]
    exact Or.inr ⟨hf,by simpa using hs⟩
  · omega

end A57
end
