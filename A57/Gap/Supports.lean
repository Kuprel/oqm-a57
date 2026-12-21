import A57.Gap.Mates

/-!
# Supported columns and the parity of a signed block

With a repeated energy, each class supplies a balanced sign line.
This makes the sizes even and the parity matrix scalar.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Signs
open Matrix Finset SpectralMixing A57.Order
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : Modes (G.adjMatrix ℝ)}

def Repeats (D : Modes (G.adjMatrix ℝ)) := ∃ i j, i ≠ j ∧ D.energy i = D.energy j

namespace Sides
variable (S : Sides D) {i j f : V}

def size (b : Bool) := (S.level b).card

theorem size_pos (b : Bool) : 0 < S.size b :=
  card_pos.mpr ⟨_,(S.mem _ _).mpr (S.chosen b)⟩

theorem sizes : S.size false + S.size true = Fintype.card V := by
  have h := card_filter_add_card_filter_not (s := univ) (fun u => S.side u = false)
  simpa [size,level] using h

theorem across (u : V → ℝ) :
    (∑ v ∈ S.level false, u v) + (∑ v ∈ S.level true, u v) = ∑ v, u v := by
  simpa [level] using sum_filter_add_sum_filter_not univ (fun v => S.side v = false) u

theorem lone (hne : i ≠ j) (he : D.energy i = D.energy j) :
    ∃ b, S.amp i (!b) = 0 := by
  rcases S.nonzero j with h|h
  · exact ⟨true,(mul_eq_zero.mp (S.split i j hne he (S.rep false))).resolve_right h⟩
  · exact ⟨false,(mul_eq_zero.mp (S.split i j hne he (S.rep true))).resolve_right h⟩

theorem on_level {b : Bool} (h : S.amp i (!b) = 0) {u : V} (hu : S.side u ≠ b) :
    D.Q u i = 0 := by
  apply (S.eq_zero _ _).mpr
  rwa [show S.side u = !b by cases b <;> simp_all]

theorem lone_sum (hp : Positive D f) {b : Bool} (h : S.amp i (!b) = 0) :
    ∑ u, D.Q u i = 0 := by
  have hne : i ≠ f := fun e => S.positive_amp hp (!b) (e ▸ h)
  have e := congrFun (congrFun D.cols i) f
  rw [mul_apply,one_apply,if_neg hne] at e
  apply mul_right_cancel₀ (S.positive_amp hp b)
  rw [zero_mul,← e,Finset.sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [transpose_apply,S.entry u f,S.positive_sign hp,Int.cast_one,one_mul]
  by_cases hu : S.side u = b
  · rw [hu]
  · rw [S.on_level h hu,zero_mul,zero_mul]

theorem even_size (hp : Positive D f) (hr : Repeats D) (b : Bool) : Even (S.size b) := by
  obtain ⟨a,c,he,hac⟩ := hr
  obtain ⟨k,_,hk⟩ := S.supports he hac b
  have ha : S.amp k b ≠ 0 := by
    have h := S.nonzero k
    cases b <;> simp_all
  have hz : (∑ u ∈ S.level b, S.sign k u) = 0 := by
    apply Int.cast_injective (α := ℝ)
    apply mul_right_cancel₀ ha
    rw [Int.cast_sum,Int.cast_zero,zero_mul,← S.lone_sum hp hk,Finset.sum_mul,level,sum_filter]
    refine sum_congr rfl fun u _ => ?_
    split
    · next h => rw [S.entry u k,h]
    · next h => exact (S.on_level hk h).symm
  have ev : Even (∑ u ∈ S.level b, ((1:ℤ) - S.sign k u)) := by
    apply even_sum
    intro u _
    rcases S.one k u with h|h <;> norm_num [h,Int.even_iff]
  rw [sum_sub_distrib,hz,sub_zero,sum_const,nsmul_eq_mul,mul_one] at ev
  exact_mod_cast ev

theorem parities (hr : Repeats D) :
    ∃ m : ℤ, ∀ k, Even (S.block k false false - m) ∧
      Even (S.block k true true - m) ∧ Even (S.block k false true) ∧ Even (S.block k true false) := by
  obtain ⟨a,b,h,he⟩ := hr
  obtain ⟨u,hu,ha⟩ := S.supports h he false
  obtain ⟨v,hv,hb⟩ := S.supports h he true
  have e : S.block u false false = S.block v true true := by
    apply Int.cast_injective (α := ℝ)
    rw [← (S.internal u false ha).1,← (S.internal v true hb).1,← hu,← hv]
  refine ⟨S.block u false false,fun k => ?_⟩
  obtain ⟨hx,hc⟩ := S.supported_parity ha k
  obtain ⟨hy,hd⟩ := S.supported_parity hb k
  rw [← e] at hy
  exact ⟨hx,hy,hd,hc⟩

end Sides
end A57.Signs
end
