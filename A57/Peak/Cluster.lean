import A57.Peak.Ground

/-!
# Passing the square-class mass formula to the partition by state
-/
set_option autoImplicit false
noncomputable section
namespace A57.Peak
open Finset Matrix
open scoped Classical

open A57.Order A57.Order.RootCode
variable {V : Type*} [Fintype V] [DecidableEq V] {C : RootCode V} {z : V → ℝ}
  (h : C.Keep z)

variable {h}
namespace Hole
variable (H : Hole h)


theorem part_iff (l : Level h) (u : V) :
    u ∈ H.parts l ↔ index h u ∈ H.cluster l := by
  have he : root h H.j u = value h H.j (index h u) ∨
      root h H.j u = -value h H.j (index h u) := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    apply Subtype.ext
    exact same h H.j (picked h (index h u)).symm
  rw [H.in_cluster,ne_eq,← H.zero,parts,in_part]
  rcases he with e|e
  · rw [e]; rfl
  · rw [e,mul_neg,neg_ne_zero]
    exact and_congr Iff.rfl neg_mem_iff

theorem convert_mass (l : Level h) (hl : l ≠ H.t) :
    ∃ d : ℕ, ((2:ℝ)^d) * ∑ u ∈ H.parts l, C.frame u H.j ^ 2 = 1 := by
  obtain ⟨d,hd⟩ := power_two h H.j
  have hm := balance h H.j (value h H.j l) ((H.zero l).not.mpr hl)
    ((root_system h H.j).sq_mem _)
  rw [hd] at hm
  have he := congrArg (field h H.j).val hm
  have he' (u : V) : (field h H.j).val (root h H.j u) = C.point u H.j := rfl
  simp only [map_mul,map_sum,map_pow,map_ofNat,he',Nat.cast_pow,Nat.cast_ofNat] at he
  refine ⟨d,?_⟩
  rw [← normalized C H.j]
  simp only [point_mul,mul_pow,← Finset.mul_sum,parts]
  rw [mul_left_comm,he]

theorem piece (l : Level h) (u : V) :
    H.len * (if u ∈ H.parts l then C.frame u H.j ^ 2 else 0) =
      if index h u ∈ H.cluster l then H.len * C.frame (pick h (index h u)) H.j ^ 2
      else 0 := by
  simp only [H.part_iff,mul_ite,mul_zero]
  simp only [point_mul,mul_pow]
  rw [same h H.j (picked h (index h u)).symm]

theorem total_weight (s : Finset (Level h)) :
    ∑ t : Level h, ∑ u ∈ group h t,
      (if index h u ∈ s then H.len * C.frame (pick h (index h u)) H.j ^ 2 else 0)
      = ((∑ t ∈ s, weight h t:ℕ):ℝ) := by
  have hz : ∑ t ∈ s, (weight h t:ℝ) =
      ∑ t, if t ∈ s then (weight h t:ℝ) else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [Nat.cast_sum,hz]
  apply sum_congr rfl
  intro t _
  by_cases ht : t ∈ s
  · rw [if_pos ht,← H.equation t]
    have he (u) (hu : u ∈ group h t) :
        (if index h u ∈ s then H.len * C.frame (pick h (index h u)) H.j ^ 2 else 0)
          = H.len * C.frame (pick h t) H.j ^ 2 := by rw [(member h).mp hu,if_pos ht]
    rw [sum_congr rfl he,sum_const,nsmul_eq_mul]
    rfl
  · rw [if_neg ht]
    exact sum_eq_zero fun u hu => by rw [(member h).mp hu,if_neg ht]

theorem distribution (l : Level h) (hl : l ≠ H.t) :
    ∃ d : ℕ, 2^d * ∑ t ∈ H.cluster l, weight h t = H.len := by
  obtain ⟨d,hd⟩ := H.convert_mass l hl
  have he := H.total_weight (H.cluster l)
  rw [total] at he
  simp only [← H.piece,← Finset.mul_sum,← sum_filter,filter_mem_eq_inter,univ_inter] at he
  refine ⟨d,?_⟩
  suffices (2:ℝ)^d * ((∑ t ∈ H.cluster l, weight h t:ℕ):ℝ) = H.len by exact_mod_cast this
  rw [← he,mul_left_comm,hd,mul_one]

end Hole

end A57.Peak
end
