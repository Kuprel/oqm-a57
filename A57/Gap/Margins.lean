import A57.Gap.PlaneSum

/-!
# The numerical gaps

Only the endpoints matter on each interval, by concavity. The reserve
at equal sizes is 50 after weighting. This leaves a margin of 25 at 120.
-/
set_option autoImplicit false
namespace A57.Gap

theorem equal_margin (n : ℝ) (lo : 8 ≤ n) (hi : n ≤ 120) :
    ∃ P : ℕ, 50 ≤ P ∧ P ≤ 1320 ∧
      (integerLoss 1 P:ℝ) + planeLoss 1 P < (n-2)*P+50-(13*n^2/2-8*n) := by
  have t := equal_table
  simp only [entries,List.map_cons,List.map_nil,List.cons.injEq,Prod.mk.injEq] at t
  obtain ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩,⟨g,h⟩,_⟩ := t
  by_cases h₀ : n ≤ 16
  · refine ⟨160,by decide,by decide,?_⟩
    rw [a,b]
    norm_num
    nlinarith
  by_cases h₁ : n ≤ 44
  · refine ⟨400,by decide,by decide,?_⟩
    rw [c,d]
    norm_num
    nlinarith
  by_cases h₂ : n ≤ 88
  · refine ⟨900,by decide,by decide,?_⟩
    rw [e,f]
    norm_num
    nlinarith
  refine ⟨1320,by decide,by decide,?_⟩
  rw [g,h]
  norm_num
  nlinarith

theorem unequal_margin (n a : ℝ) (ha : 0 ≤ a) (hi : n ≤ 128)
    (hl : n = 6 ∧ a = 16 ∨ 8 ≤ n) :
    ∃ P : ℕ, 16 ≤ P ∧ P ≤ 169 ∧
      ∀ d : ℕ, d = 2 ∨ d = 3 →
        (integerLoss d P:ℝ) + planeLoss d P < (n-2)*P+a-n*(n-1) := by
  have t := twice_table
  have u := other_table
  simp only [entries,List.map_cons,List.map_nil,List.cons.injEq,Prod.mk.injEq] at t u
  obtain ⟨⟨a₁,a₂⟩,⟨b₁,b₂⟩,⟨c₁,c₂⟩,_⟩ := t
  obtain ⟨⟨d₁,d₂⟩,⟨e₁,e₂⟩,⟨f₁,f₂⟩,_⟩ := u
  by_cases h₀ : n ≤ 16
  · refine ⟨25,by decide,by decide,?_⟩
    rintro _ (rfl|rfl) <;> simp only [a₁,a₂,d₁,d₂] <;> norm_num <;>
      rcases hl with ⟨rfl,rfl⟩|hl <;> nlinarith
  by_cases h₁ : n ≤ 48
  · refine ⟨64,by decide,by decide,?_⟩
    rintro _ (rfl|rfl) <;> simp only [b₁,b₂,e₁,e₂] <;> norm_num <;> nlinarith
  refine ⟨169,by decide,by decide,?_⟩
  rintro _ (rfl|rfl) <;> simp only [c₁,c₂,f₁,f₂] <;> norm_num <;> nlinarith

end A57.Gap
