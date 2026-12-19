import A57.FourFrame

/-!
# The four binary points and the two indivisible ones
-/
set_option autoImplicit false
noncomputable section
namespace A57.FourFrame
open Matrix Finset SpectralMixing SpectralMixing.Layers A57.Order
open scoped Classical

variable {a b : ℝ} (ha : a^2+b^2 = 1/2) (hd : a^2 ≠ b^2)

def bit (x : ℝ) := x = 0 ∨ x = 1

theorem coords (x y u v : ℝ) : z x y = z u v ↔ x = u ∧ y = v := by
  constructor
  · intro he
    have e0 := congrFun he 0
    have e1 := congrFun he 1
    simp [z] at e0 e1
    constructor <;> linarith
  · rintro ⟨rfl,rfl⟩
    rfl

theorem zero_coords : z 0 0 = 0 := by
  funext i
  fin_cases i <;> simp [z]

theorem add_coords (x y u v : ℝ) : z x y + z u v = z (x+u) (y+v) := by
  funext i
  fin_cases i <;> simp [z] <;> ring

theorem block_binary {x y : ℝ} (hx : bit x) (hy : bit y) :
    (∀ u, M x y u u = 0) ∧ ∀ u v, M x y u v = 0 ∨ M x y u v = 1 := by
  refine ⟨fun u => ?_,fun u v => ?_⟩
  · fin_cases u <;> rfl
  · fin_cases u <;> fin_cases v <;> first | exact Or.inl rfl | exact hx | exact hy

include hd in
theorem nearest (v : I → ℝ) :
    (geometry (orth ha)).Nearest v ↔ ∃ x y, bit x ∧ bit y ∧ v = z x y := by
  rw [← Marked.assembly,clique_iff]
  constructor
  · rintro ⟨h,hb⟩
    exact ⟨_,_,hb 0 1,hb 0 2,loop ha hd v h⟩
  · rintro ⟨x,y,hx,hy,rfl⟩
    rw [read ha]
    exact block_binary hx hy

theorem axis {x y u v : ℝ} (hx : bit x) (hy : bit y) (hu : bit u) (hv : bit v)
    (he : x+u+y+v = 1) : z x y = 0 ∨ z u v = 0 := by
  have h1 : 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ u ∧ 0 ≤ v := by
    unfold bit at *
    refine ⟨?_,?_,?_,?_⟩
    · rcases hx with rfl|rfl <;> norm_num
    · rcases hy with rfl|rfl <;> norm_num
    · rcases hu with rfl|rfl <;> norm_num
    · rcases hv with rfl|rfl <;> norm_num
  by_cases h : x = 0 ∧ y = 0
  · exact Or.inl (by rw [h.1,h.2,zero_coords])
  · have h2 : x = 1 ∨ y = 1 := by unfold bit at hx hy; tauto
    have h3 : 1 ≤ x+y := by rcases h2 with h2|h2 <;> linarith
    exact Or.inr (by rw [show u = 0 by linarith,show v = 0 by linarith,zero_coords])

include hd in
theorem atoms (w : I → ℝ) :
    (geometry (orth ha)).Atom w ↔ w = z 1 0 ∨ w = z 0 1 := by
  rw [Marked.atom_iff,nearest ha hd]
  constructor
  · rintro ⟨⟨x,y,hx,hy,rfl⟩,hne,hc⟩
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · exact (hne zero_coords).elim
    · exact Or.inr rfl
    · exact Or.inl rfl
    · have hn (x y : ℝ) (hx : bit x) (hy : bit y) :
          (geometry (orth ha)).Nearest (z x y) := (nearest ha hd _).mpr ⟨x,y,hx,hy,rfl⟩
      have h := hc _ _ (hn 1 0 (Or.inr rfl) (Or.inl rfl)) (hn 0 1 (Or.inl rfl) (Or.inr rfl))
        (by rw [add_coords,add_zero,zero_add])
      rw [← zero_coords,coords,coords] at h
      norm_num at h
  · intro h
    obtain ⟨x,y,hx,hy,rfl,hs⟩ : ∃ x y, bit x ∧ bit y ∧ w = z x y ∧ x+y = 1 := by
      rcases h with e|e
      · exact ⟨1,0,Or.inr rfl,Or.inl rfl,e,add_zero _⟩
      · exact ⟨0,1,Or.inl rfl,Or.inr rfl,e,zero_add _⟩
    refine ⟨⟨x,y,hx,hy,rfl⟩,?_,?_⟩
    · rw [Ne,← zero_coords,coords]
      rintro ⟨rfl,rfl⟩
      norm_num at hs
    · intro l r hl hr he
      obtain ⟨u,v,hu,hv,rfl⟩ := (nearest ha hd _).mp hl
      obtain ⟨p,q,hp,hq,rfl⟩ := (nearest ha hd _).mp hr
      rw [add_coords,coords] at he
      exact axis hu hv hp hq (by linarith)

end A57.FourFrame
end
