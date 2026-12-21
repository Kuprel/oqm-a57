import A57.Lift.Contrast

/-!
# Odd order excludes two disjoint exceptional pairs
-/
set_option autoImplicit false
noncomputable section
namespace A57.Lift
open Finset Matrix
open scoped Classical

open SpectralMixing IsLocalRing A57.Parity
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {R : ValuationSubring ℝ} {D : Modes (G.adjMatrix ℝ)}

variable [CharP (ResidueField R) 2] (T : Chart R D) {i j k l : V}

omit [CharP (ResidueField R) 2] in
theorem inner (h : i ≠ j) :
    ∑ u, R.subtype (T.q u i)*R.subtype (T.q u j) = 0 := by
  apply mul_right_cancel₀ (mul_ne_zero (T.nz i) (T.nz j))
  rw [zero_mul,sum_mul,← D.cross h]
  exact sum_congr rfl fun u _ => by rw [mul_mul_mul_comm,T.spec,T.spec]

omit [Fintype V] [DecidableEq V] in
theorem odd_sum {U : Type*} [Fintype U] (ho : Odd (Fintype.card U)) {x y : U → R}
    (hx : ∀ u, residue R (x u) = 1) (hy : ∀ u, residue R (y u) = 1)
    (he : ∑ u, R.subtype (x u) * R.subtype (y u) = 0) : False := by
  have h : (∑ u, x u*y u) = 0 := R.subtype_injective (by
    rw [map_sum,map_zero]
    simpa only [map_mul] using he)
  have hb := congrArg (residue R) h
  simp only [map_sum,map_mul,hx,hy,sum_const,card_univ,nsmul_eq_mul,mul_one,
    map_zero] at hb
  obtain ⟨m,hm⟩ := ho
  rw [hm,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,
    show (2:ResidueField R)=0 by exact_mod_cast CharP.cast_eq_zero (ResidueField R) 2,
    zero_mul,zero_add] at hb
  exact one_ne_zero hb

theorem disjoint (ho : Odd (Fintype.card V))
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    (h : ContainsOne (T.q.col i) (T.q.col j))
    (h' : ContainsOne (T.q.col k) (T.q.col l)) : False := by
  obtain ⟨x,a,b,hx,ex⟩ := h
  obtain ⟨y,c,d,hy,ey⟩ := h'
  apply odd_sum ho hx hy
  simp only [ex,ey,col_apply,add_mul,mul_add,sum_add_distrib,← mul_assoc]
  have hterm (s t : ℝ) (p q : V) (hn : p ≠ q) :
      (∑ u, s * R.subtype (T.q u p) * t * R.subtype (T.q u q)) = 0 := by
    rw [← mul_zero (s*t),← inner T hn,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [hterm _ _ _ _ hik,hterm _ _ _ _ hjk,hterm _ _ _ _ hil,hterm _ _ _ _ hjl]
  norm_num

end A57.Lift
end
