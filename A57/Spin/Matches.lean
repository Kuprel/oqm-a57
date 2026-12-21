import A57.Spin.Wiring
import A57.Spin.Keys

/-!
# Computing the matching action at every frequency
-/
set_option autoImplicit false
noncomputable section
namespace A57.Spin
open Finset Matrix
open scoped Classical

open A57.Witness A57.Witness.Word A57.Witness.Double
variable {l n m : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z]

namespace Carrier
variable (R : Carrier Z l)

variable (P : Paired l)

def result (i : Dir l) (b : Bool) (s : ℤ) (p : Marker l) (u : Z) :=
  ∑ z, (char p z:ℝ) * R.localValue P i b s z u

theorem split_result (i : Dir l) (b : Bool) (s : ℤ) (c : Bool) (p : Core l) (u : Z) :
    R.result P i b s (bit c p) u =
      (∑ z, (char p z:ℝ) * (((|P.mask i b z|:ℤ) * R.totalAt u +
          (s:ℝ)*P.mask i b z * R.response i u) / 2)) +
      sign c true * ((fourier (reserve i b).raw p:ℝ) * R.totalAt u) := by
  unfold result
  refine Eq.trans (halves (n := 2*pairs l) (fun z =>
    (char (bit c p) z:ℝ) * R.localValue P i b s z u)) ?_
  congr 1
  · exact sum_congr rfl fun z _ => by
      change ((sign c false * char p z : ℤ):ℝ) * _ = _
      rw [show sign c false = 1 by simp [sign],one_mul]
      rfl
  · rw [fourier,Int.cast_sum,sum_mul,mul_sum]
    refine sum_congr rfl fun z _ => ?_
    change ((sign c true * char p z : ℤ) : ℝ) *
      (((reserve i b).raw z : ℝ) * R.totalAt u) = _
    push_cast
    ring

theorem ordinary (i : Dir l) (b : Bool) (s : ℤ) (c : Bool) (p : Core l) :
    R.result P i b s (bit c p) R.base = R.light P c p i b := by
  rw [R.split_result]
  have hs (z : Core l) :
      (char p z:ℝ) * (((|P.mask i b z|:ℤ) * R.totalAt R.base +
          (s:ℝ)*P.mask i b z * R.response i R.base) / 2) =
      ((char p z * |P.mask i b z|:ℤ) : ℝ) * R.halfSize := by
    rw [totalAt,if_pos rfl,R.balanced,Int.cast_mul]
    push_cast
    ring
  simp only [hs,← sum_mul,← Int.cast_sum]
  rw [totalAt,if_pos rfl,light,Paired.charge]
  simp only [fourier]
  push_cast
  ring

theorem extraordinary (i : Dir l) (b : Bool) (s : ℤ) (c : Bool) (p : Core l)
    {u : Z} (hu : u ≠ R.base) : R.result P i b s (bit c p) u =
        (s:ℝ) * fourier (P.mask i b) p * R.response i u / 2 := by
  rw [R.split_result]
  simp only [totalAt,if_neg hu,mul_zero,zero_add,add_zero]
  rw [fourier,Int.cast_sum,mul_sum,sum_mul,sum_div]
  refine sum_congr rfl fun z _ => ?_
  rw [Int.cast_mul]
  ring

theorem computed (v : Side l) (i : Dir l) (b : Bool) (p : Marker l) (u : Z) :
    R.result P i (v.2 ^^ b) (signAt v.1 v.2 b i) p u =
      (R.panel P (p,u)).coeff v i b := by
  change Word (2*pairs l+1) at p
  cases p
  rename_i c p
  by_cases h : u = R.base
  · subst u
    rw [R.ordinary]
    simp only [panel,Panel.coeff,↓reduceIte]
    rfl
  rw [R.extraordinary _ _ _ _ _ _ h]
  simp only [panel,if_neg h,Panel.coeff]
  change _ = (R.dark P p u i : ℝ) * coefficient (orientation p) v i b / 2
  by_cases hb : v.2 = b
  · subst b
    simp [coefficient,dark,Paired.scale]
    ring
  · have hh : (v.2 ^^ b) = true := by cases v with
      | mk x d => cases d <;> cases b <;> simp_all
    rw [hh,P.ratio,coefficient,if_neg hb,dark]
    push_cast
    ring

theorem match_action (v : Side l) (i : Dir l) (b : Bool) :
    WalshActs R.basis (R.joinAt P i (v.2 ^^ b) (signAt v.1 v.2 b i))
      (fun p u => (R.panel P (p,u)).coeff v i b) := by
  have h := translate_action R.basis _ _
    (R.join_action P i (v.2 ^^ b) (signAt v.1 v.2 b i))
  unfold WalshActs at h ⊢
  intro x u
  rw [h]
  exact congrArg _ (R.computed P v i b u.1 u.2)

end Carrier

end A57.Spin
end
