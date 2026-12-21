import A57.Lift.Normalize
import A57.Lift.Relation

/-!
# A difference either gives proportionality or reduces to one
-/
set_option autoImplicit false
noncomputable section
namespace A57.Lift
open Finset Matrix
open scoped Classical

open IsLocalRing
variable {V : Type*} [Fintype V] {R : ValuationSubring ℝ} [CharP (ResidueField R) 2]
    {x y : V → R}

theorem contrast {g : R}
    (hx : ∃ u, x u = 1)
    (he : ∀ u v, x u^2-x v^2 = g*(y u^2-y v^2)) :
    Linked x y ∨ ContainsOne x y := by
  obtain ⟨r,s,rfl⟩ := approx g
  by_cases hh : ∀ u, (2:R) ∣ x u-r*y u
  · exact Or.inl (link hx hh)
  obtain ⟨w,z,a,t,ha,hw,ht,ha',hz⟩ := top (fun u => x u-r*y u) hh
  right
  let f := fun u => z u^2+t*r*y u*z u-t^2*s*y u^2
  have hf (u) : f u = f w := by
    apply mul_left_cancel₀ (pow_ne_zero 2 ha)
    unfold f
    rw [← scale_identity ha' (hz u),← scale_identity ha' (hz w)]
    linear_combination he u w
  refine ⟨z,(R.subtype a)⁻¹,-(R.subtype r)/(R.subtype a),?_,?_⟩
  · intro u
    have eq := congrArg (residue R) (hf u)
    have h : (residue R (z u))^2 = (1:ResidueField R)^2 := by
      simpa [f,ht,hw] using eq
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp h).elim id (by rw [CharTwo.neg_eq]; exact id)
  · intro u
    have hn : R.subtype a ≠ 0 := fun h => ha (R.subtype_injective (by simpa using h))
    have hv := congrArg R.subtype (hz u)
    rw [map_sub,map_mul,map_mul] at hv
    field_simp
    linear_combination -hv

theorem both {g : ℝ} (hx : ∃ u, x u = 1) (hy : ∃ u, y u = 1)
    (he : ∀ u v, (R.subtype (x u))^2-(R.subtype (x v))^2 =
      g*((R.subtype (y u))^2-(R.subtype (y v))^2)) :
    Linked x y ∨ ContainsOne x y := by
  by_cases h : g ∈ R
  · refine contrast (g := ⟨g,h⟩) hx fun u v => R.subtype_injective ?_
    simp only [map_sub,map_pow,map_mul]
    exact he u v
  have hi := (R.mem_or_inv_mem g).resolve_left h
  have hn : g ≠ 0 := fun hz => h (hz.symm ▸ R.zero_mem)
  have e : Linked y x ∨ ContainsOne y x := by
    refine contrast (g := ⟨g⁻¹,hi⟩) hy fun u v => R.subtype_injective ?_
    simp only [map_sub,map_pow,map_mul,he]
    exact (inv_mul_cancel_left₀ hn _).symm
  exact e.imp Linked.symm ContainsOne.symm

end A57.Lift
end
