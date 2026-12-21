import A57.Gap.Coverage

/-!
# Completeness of the small table

A positive discount forces both normalized diagonals between -8 and 8
and the even coupling below 10. A spectral plane will have a nonsquare
discriminant when the reduced product is used without rounding.
-/
set_option autoImplicit false
namespace A57.Gap
open Finset


theorem diagonal_bound {x : ℤ} (he : Even x) (h : (2*x+1).natAbs^2 < 338) :
    x ∈ diagonals := by
  have hx : (2*x+1).natAbs ≤ 18 := by nlinarith
  simp [diagonals]
  rw [Int.even_iff] at he
  omega

theorem ranges {d h : ℕ} {x y : ℤ} (hd : 0 < d) (hx : Even x) (hy : Even y)
    (hh : 0 < h) (he : Even h) (hc : price d x y h < 2 * maximum d) :
    x ∈ diagonals ∧ y ∈ diagonals ∧ h ∈ couplings := by
  have e : (2*x+1).natAbs^2+(2*y+1).natAbs^2 < 338 ∧ h^2 < 100 := by
    by_cases hv : d = 1
    · subst d
      norm_num [price,base,extra,maximum] at hc
      omega
    · simp only [price,base,extra,maximum,if_neg hv] at hc
      have hf : 2*h^2 ≤ d*h^2 := Nat.mul_le_mul_right _ (by omega)
      rw [mul_assoc (8*1) d] at hc
      omega
  refine ⟨diagonal_bound hx (by omega),diagonal_bound hy (by omega),?_⟩
  have h9 : h ≤ 9 := by nlinarith [e.2]
  rw [Nat.even_iff] at he
  simp [couplings]
  omega

theorem tag_swap (d : ℕ) (x y : ℤ) (h : ℕ) : key d x y h = key d y x h := by
  rw [key,key,add_comm x y,← neg_sub x y,Int.natAbs_neg]

theorem price_swap (d : ℕ) (x y : ℤ) (h : ℕ) : price d x y h = price d y x h := by
  unfold price
  rw [add_comm ((2*x+1).natAbs^2)]

theorem in_table {d h : ℕ} {x y : ℤ} (hd : 0 < d) (hx : Even x) (hy : Even y)
    (hh : 0 < h) (he : Even h) (hc : price d x y h < 2 * maximum d)
    (hdc : d = 3 ∨ (Nat.sqrt (key d x y h).disc)^2 ≠ (key d x y h).disc) :
    ∃ r ∈ costs d, r.tag = key d x y h ∧ r.price ≤ price d x y h := by
  obtain ⟨hu,hv,hw⟩ := ranges hd hx hy hh he hc
  have ha : possible d ⟨key d x y h,price d x y h⟩ = true := by
    simpa [possible,hc] using hdc
  apply cheapest (a := ⟨key d x y h,price d x y h⟩)
  rw [candidates]
  rcases le_total x y with hl|hl
  · refine List.mem_flatMap.mpr ⟨x,hu,List.mem_flatMap.mpr ⟨y,hv,?_⟩⟩
    rw [if_neg (not_lt.mpr hl)]
    exact List.mem_filterMap.mpr ⟨h,hw,by simp only [ha,if_true]⟩
  · refine List.mem_flatMap.mpr ⟨y,hv,List.mem_flatMap.mpr ⟨x,hu,?_⟩⟩
    rw [if_neg (not_lt.mpr hl)]
    exact List.mem_filterMap.mpr ⟨h,hw,by simp only [tag_swap d y x,price_swap d y x,ha,if_true]⟩

end A57.Gap
