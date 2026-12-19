import A57.Pieces

/-!
# A continuous family on four vertices

Away from constant squared rows the entire integral lattice, its
quadratic form, its mark and its two atoms are unchanged. Whether
this frame occurs depends on the visibility obstruction.
-/
set_option autoImplicit false
noncomputable section
namespace A57.FourFrame
open Matrix Finset SpectralMixing SpectralMixing.Layers A57.Order
open scoped Classical

@[local simp] private theorem at2 {A : Type*} {n : ℕ} (x : A) (v : Fin (n+2) → A) :
    vecCons x v 2 = v 1 := rfl

@[local simp] private theorem at3 {A : Type*} {n : ℕ} (x : A) (v : Fin (n+3) → A) :
    vecCons x v 3 = v 2 := rfl

abbrev I := Fin 4
abbrev Mat := Matrix I I ℝ

def Q (a b : ℝ) : Mat :=
  !![1/2,  1/2,  a,  b;
     1/2,  1/2, -a, -b;
     1/2, -1/2,  b, -a;
     1/2, -1/2, -b,  a]

def z (x y : ℝ) : I → ℝ := ![x + 2*y,x - 2*y,-x,-x]

def M (x y : ℝ) : Mat :=
  !![0,x,y,y; x,0,y,y; y,y,0,x; y,y,x,0]

variable {a b : ℝ} (ha : a^2+b^2 = 1/2) (hd : a^2 ≠ b^2)

set_option maxHeartbeats 900000 in
include ha in
theorem orth : (Q a b)ᵀ * Q a b = 1 := by
  ext u v
  fin_cases u <;> fin_cases v <;>
    norm_num [Matrix.mul_apply,Fin.sum_univ_four,Matrix.one_apply,I,Fin.ext_iff,Q] <;> nlinarith

theorem alt (v : I → ℝ) :
    (form (Q a b) v 0 0 - form (Q a b) v 2 2) = (a^2-b^2)*(v 2-v 3) := by
  norm_num [entry,Fin.sum_univ_four,Q]
  ring

theorem profiles (v : I → ℝ) (u : I) :
    form (Q a b) v u u = form (Q a b) v 0 0 ∨
    form (Q a b) v u u = form (Q a b) v 2 2 := by
  fin_cases u <;> norm_num [entry,Fin.sum_univ_four,Q]

theorem shape : Shape (Q a b) ↔ a^2 ≠ b^2 := by
  constructor
  · rintro ⟨_,u,v,⟨_,⟨w,rfl⟩,hne⟩,_⟩ h
    have he : form (Q a b) w 0 0 = form (Q a b) w 2 2 := by
      rw [← sub_eq_zero,alt,h,sub_self,zero_mul]
    rcases profiles (a := a) (b := b) w u with hu|hu <;>
      rcases profiles (a := a) (b := b) w v with hv|hv <;> exact hne (by rw [hu,hv] <;> tauto)
  · intro h
    refine ⟨⟨0,?_⟩,0,2,⟨_,⟨Pi.single 2 1,rfl⟩,?_⟩,?_⟩
    · intro u v
      have e (i : I) : Q a b i 0 = 1/2 := by fin_cases i <;> rfl
      rw [e,e]
      norm_num
    · rw [← sub_ne_zero,alt]
      simpa [I,Fin.ext_iff] using sub_ne_zero.mpr h
    · intro u
      have he : (∀ v, form (Q a b) v u u = form (Q a b) v 0 0) ∨
          (∀ v, form (Q a b) v u u = form (Q a b) v 2 2) := by
        fin_cases u
        · exact Or.inl (fun _ => rfl)
        · left; intro w; norm_num [entry,Fin.sum_univ_four,Q]
        · exact Or.inr (fun _ => rfl)
        · right; intro w; norm_num [entry,Fin.sum_univ_four,Q]
      rcases he with he|he
      · exact ⟨0,by rintro _ ⟨v,rfl⟩; simp [he v]⟩
      · exact ⟨1,by rintro _ ⟨v,rfl⟩; simp [he v]⟩

set_option maxHeartbeats 1200000 in
include ha in
theorem read (x y : ℝ) : form (Q a b) (z x y) = M x y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [entry,Fin.sum_univ_four,z,Q,M] <;>
    first | ring1 | linear_combination x * ha | linear_combination -x * ha

include ha hd in
theorem loop (v : I → ℝ) (h : ∀ u, form (Q a b) v u u = 0) :
    v = z (form (Q a b) v 0 1) (form (Q a b) v 0 2) := by
  have he := alt (a := a) (b := b) v
  rw [h 0,h 2,sub_zero,eq_comm] at he
  have ht := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hd))
  have h0 := h 0
  norm_num [entry,Fin.sum_univ_four,Q,ht] at h0
  funext i
  fin_cases i <;> norm_num [entry,Fin.sum_univ_four,Q,z,ht] <;>
    linarith! [congrArg (fun r : ℝ => r*v 3) ha]

include ha hd in
theorem integral (v : I → ℝ) :
    v ∈ Order.spectrum (Q a b) ↔ ∃ x y : ℤ, v = z (x:ℝ) (y:ℝ) := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := h.2 0 1
    obtain ⟨y,hy⟩ := h.2 0 2
    exact ⟨x,y,by rw [← hx,← hy]; exact loop ha hd v h.1⟩
  · rintro ⟨x,y,rfl⟩
    change (∀ u, form _ _ u u = 0) ∧ ∀ u v, whole (form _ _ u v)
    rw [read ha]
    refine ⟨fun u => ?_,fun u v => ?_⟩
    · fin_cases u <;> rfl
    · fin_cases u <;> fin_cases v <;>
        first | exact ⟨x,rfl⟩ | exact ⟨y,rfl⟩ | exact ⟨0,by simp [M]⟩

theorem metric (x y : ℝ) : z x y ⬝ᵥ z x y = 4*x^2 + 8*y^2 := by
  norm_num [dotProduct,z,Fin.sum_univ_four]
  ring

include ha in
theorem mark (x y : ℝ) : squaredSums (Q a b) ⬝ᵥ z x y = 4*x + 8*y := by
  rw [mark_eq,read ha]
  norm_num [Fin.sum_univ_four,M]
  ring

end A57.FourFrame
end
