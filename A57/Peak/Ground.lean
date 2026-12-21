import A57.Peak.Hole

/-!
# The residual square classes lie over the rational field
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


open SpectralMixing.Layers

theorem rational (u : V) : rat (C.frame u H.j ^ 2) := by
  let l := index h u
  have hp : (size h l:ℝ) ≠ 0 := by exact_mod_cast (pos h l).ne'
  have hn : (H.len:ℝ) ≠ 0 := by exact_mod_cast H.len_pos.ne'
  refine ⟨(weight h l:ℚ) / (size h l * H.len),?_⟩
  rw [Rat.cast_div,Rat.cast_natCast,Rat.cast_mul,Rat.cast_natCast,Rat.cast_natCast,
    eq_div_iff (mul_ne_zero hp hn)]
  rw [mul_comm,mul_assoc,weight_cast]
  exact mass h H.hit H.single H.residual u

theorem rational_p : rat (C.p H.j ^ 2) := by
  rcases C.pivot H.j with e|⟨_,e⟩
  · simpa [point_mul,e] using H.rational C.a
  · simpa [point_mul,e] using H.rational C.b

theorem ground : base h H.j = ⊥ := by
  have he := (H.rational C.b).div H.rational_p
  rw [point_mul,mul_pow,mul_comm,mul_div_cancel_right₀ _ (pow_ne_zero _ (C.nz H.j))] at he
  obtain ⟨q,hq⟩ := he
  apply le_bot_iff.mp
  rw [base,IntermediateField.adjoin_le_iff]
  rintro x (rfl : x = _)
  apply IntermediateField.mem_bot.mpr
  refine ⟨q,Subtype.ext ?_⟩
  simpa [root_val] using hq.symm

def parts (l : Level h) :=
  Quadratic.part (base h H.j) (root h H.j) (value h H.j l)
def cluster (l : Level h) := univ.filter fun k => pick h k ∈ H.parts l

theorem zero (l : Level h) : root h H.j (pick h l) = 0 ↔ l = H.t := by
  constructor
  · intro hz
    by_contra hc
    apply H.seen l hc
    have he : C.point (pick h l) H.j = 0 := congrArg Subtype.val hz
    rw [point_mul,he,mul_zero]
  · rintro rfl
    apply Subtype.ext
    exact (mul_eq_zero.mp (absent h H.hit H.single H.residual)).resolve_left (C.nz H.j)

omit [DecidableEq V] in
theorem in_part {L : Type*} [Field L] [Algebra ℚ L] (F : IntermediateField ℚ L)
    (r : V → L) (y : L) (u : V) : u ∈ Quadratic.part F r y ↔ r u ≠ 0 ∧ y*r u ∈ F := by
  simp [Quadratic.part]

theorem in_cluster (l k : Level h) :
    k ∈ H.cluster l ↔ k ≠ H.t ∧ value h H.j l * value h H.j k ∈ base h H.j := by
  constructor
  · intro hm
    obtain ⟨hk,hv⟩ := (in_part _ _ _ _).mp (mem_filter.mp hm).2
    exact ⟨(H.zero k).not.mp hk,hv⟩
  · rintro ⟨hk,hv⟩
    exact mem_filter.mpr ⟨mem_univ _,(in_part _ _ _ _).mpr ⟨(H.zero k).not.mpr hk,hv⟩⟩

theorem self (l : Level h) (hl : l ≠ H.t) : l ∈ H.cluster l := by
  rw [H.in_cluster,← sq]
  exact ⟨hl,(root_system h H.j).sq_mem _⟩

end Hole

end A57.Peak
end
