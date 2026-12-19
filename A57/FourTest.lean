import A57.FourPieces

/-!
# Which frames in the circle occur?

The collision obstruction on this family vanishes precisely off the
coordinate axes. On the axes the two zero-energy columns are disjoint.
-/
set_option autoImplicit false
noncomputable section
namespace A57.FourFrame
open Matrix Finset SpectralMixing SpectralMixing.Layers A57.Order
open scoped Classical

variable {a b x y : ℝ} (ha : a^2 + b^2 = 1/2)

@[local simp] private theorem vec2 {A : Type*} {n : ℕ} (x : A) (v : Fin (n+2) → A) :
    vecCons x v 2 = v 1 := rfl

@[local simp] private theorem vec3 {A : Type*} {n : ℕ} (x : A) (v : Fin (n+3) → A) :
    vecCons x v 3 = v 2 := rfl

include ha in
theorem nonconstant (h : a*b = 0) : a^2 ≠ b^2 := by
  rcases mul_eq_zero.mp h with e|e <;> rw [e] at ha ⊢ <;> linarith

include ha in
theorem collision_bits (hx : bit x) (hy : bit y) :
    collision (Q a b) (z x y) ≠ 0 ↔ a*b = 0 ∧ x = 0 ∧ y = 1 := by
  rw [collision_iff]
  constructor
  · intro h
    have hab : a*b = 0 := h 2 3 (by decide) rfl 0
    have hy' : y = 1 := by
      rcases hy with rfl | h1
      · have hh : (1/2:ℝ)*(1/2:ℝ) = 0 := h 0 1 (by decide) (by norm_num [z]) 0
        norm_num at hh
      · exact h1
    refine ⟨hab,?_,hy'⟩
    subst y
    rcases hx with h0|rfl
    · exact h0
    · have h1 : (1/2:ℝ)*a = 0 := h 1 2 (by decide) (by norm_num [z]) 0
      have h2 : (1/2:ℝ)*b = 0 := h 1 3 (by decide) (by norm_num [z]) 0
      rw [show a = 0 by linarith,show b = 0 by linarith] at ha
      norm_num at ha
  · rintro ⟨h,rfl,rfl⟩ i j hn he u
    have hpair : (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) := by
      revert he hn; fin_cases i <;> fin_cases j <;> norm_num [I,Fin.ext_iff,z]
    rcases hpair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases u <;>
      simp [Q,h,show b*a = 0 by rwa [mul_comm]]

theorem selects (v : I → ℝ) :
    Selects (orth ha) v ↔ a*b = 0 ∧ v = z 0 1 := by
  rw [Selects,shape,Marked.assembly]
  constructor
  · rintro ⟨hd,hn,hc⟩
    obtain ⟨x,y,hx,hy,rfl⟩ := (nearest ha hd v).mp hn
    obtain ⟨h,rfl,rfl⟩ := (collision_bits ha hx hy).mp hc
    exact ⟨h,rfl⟩
  · rintro ⟨h,rfl⟩
    have hd := nonconstant ha h
    refine ⟨hd,(nearest ha hd _).mpr ⟨0,1,Or.inl rfl,Or.inr rfl,rfl⟩,?_⟩
    exact (collision_bits ha (Or.inl rfl) (Or.inr rfl)).mpr ⟨h,rfl,rfl⟩

theorem outputs : matrices (orth ha) = if a*b = 0 then {M 0 1} else ∅ := by
  ext X
  rw [matrices,mem_image]
  simp only [mem_family,selects ha]
  split
  · rename_i h
    rw [mem_singleton]
    exact ⟨fun ⟨v,⟨_,hv⟩,he⟩ => by rw [← he,hv,read ha],
      fun he => ⟨_,⟨h,rfl⟩,by rw [he,read ha]⟩⟩
  · simp [*]

include ha in
theorem occurs :
    (∃ (G : SimpleGraph I) (D : Modes (G.adjMatrix ℝ)),
      G.Connected ∧ (timeAverage G).rank = 2 ∧ D.Split ∧ D.Q = Q a b) ↔ a*b = 0 := by
  rw [← count_positive (orth ha),← count_exact,outputs ha]
  split <;> simp [*]

theorem obstruction (hd : a^2 ≠ b^2) :
    (geometry (orth ha)).Nonzero (difference (Q a b)) ↔ a*b = 0 := by
  have hh := (coefficient_test (Q a b) (orth ha)).trans (occurs ha)
  rwa [and_iff_right (shape.mpr hd)] at hh

end A57.FourFrame
end
