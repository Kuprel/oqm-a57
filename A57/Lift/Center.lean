import A57.Parity

/-!
# A balanced integer coordinate with an odd entry
-/
set_option autoImplicit false
noncomputable section
namespace A57.Lift
open Finset Matrix
open scoped Classical

variable {V : Type*} [Fintype V] {B : V → V → ℝ}

def Direction (B : V → V → ℝ) (d : V → ℤ) :=
  (∑ u, d u) = 0 ∧ ∀ i, ∃ b t : ℝ, ∀ u, B u i = b + t*d u

theorem primitive {d : V → ℤ} (h : Direction B d) {u} (hu : d u ≠ 0) :
    ∃ w, Direction B w ∧ ∃ v, Odd (w v) := by
  by_cases he : ∃ v, Odd (d v)
  · exact ⟨d,h,he⟩
  have hp (v) : Even (d v) := by
    by_contra hn
    exact he ⟨v,Int.not_even_iff_odd.mp hn⟩
  choose w hw using fun v => even_iff_two_dvd.mp (hp v)
  have hs : Direction B w := by
    constructor
    · have he' := h.1
      simp only [hw,← mul_sum] at he'
      exact (mul_eq_zero.mp he').resolve_left (by decide)
    · intro i
      obtain ⟨b,t,ht⟩ := h.2 i
      exact ⟨b,2*t,fun v => by rw [ht,hw]; push_cast; ring⟩
  have hn : w u ≠ 0 := fun hh => hu (by rw [hw,hh,mul_zero])
  exact primitive hs hn
termination_by (d u).natAbs
decreasing_by
  rw [hw,Int.natAbs_mul]
  have ht : (0:ℕ) < (w u).natAbs := Int.natAbs_pos.mpr hn
  norm_num
  omega

theorem center {w : V → ℤ} (h : ∀ i, ∃ b t : ℝ, ∀ u, B u i = b + t*w u)
    {a b : V} (hne : w a ≠ w b) : ∃ d, Direction B d ∧ ∃ v, Odd (d v) := by
  let n := Fintype.card V
  let m := ∑ v, w v
  let d := fun u => (n:ℤ) * w u - m
  have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨a⟩
  have hd : Direction B d := by
    constructor
    · simp only [d,n,m,sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,sub_self]
    intro i
    obtain ⟨q,t,ht⟩ := h i
    refine ⟨q+t*m/n,t/n,fun u => ?_⟩
    rw [ht]
    unfold d
    push_cast
    field_simp
    ring
  have he : ∃ u, d u ≠ 0 := by
    by_contra! he
    have ha := he a
    have hb := he b
    unfold d at ha hb
    exact hne (mul_left_cancel₀ (by omega : (n:ℤ) ≠ 0)
      ((sub_eq_zero.mp ha).trans (sub_eq_zero.mp hb).symm))
  obtain ⟨u,hu⟩ := he
  exact primitive hd hu

end A57.Lift
end
