import Witness.Cyclic
import Witness.Compact
import Witness.Doubling

/-!
# An explicit Hadamard order for each odd part

The positive and negative halves of the cyclic group are disjoint.
After multiplying by the twisted Walsh matrix, each contributes
a sign exactly on its own half. The identity term supplies the diagonal.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness.Jordan
open Matrix Finset Golay
open scoped Kronecker
variable {J V : Type} [Fintype V] [DecidableEq V]

theorem normalize {h q : ℕ} (M : Mat V) (hs : Signs M)
    (ho : M * Mᵀ = (Fintype.card V : ℝ) • (1 : Mat V))
    (hc : Fintype.card V = h) (he : h = 2*q) (hp : 0 < q) : Has h := by
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  have sq (x y : V) : M x y * M x y = 1 := by
    rw [← pow_two,← sq_abs,hs,one_pow]
  refine ⟨V,inferInstance,inferInstance,⟨⟨.of (fun i j => M j i * M v i),
    v,fun i => sq v i,?_,q,hp,hc.trans he,?_⟩⟩,hc⟩
  · intro i j
    rw [← abs_eq (show (0:ℝ) ≤ 1 by norm_num),of_apply,abs_mul,hs,hs,one_mul]
  · intro i j
    have h := congrArg (fun N => N i j) ho
    simp only [mul_apply,transpose_apply,Matrix.smul_apply,one_apply,smul_eq_mul,hc,he] at h
    simp only [of_apply,mul_mul_mul_comm (M _ _) (M v _) (M _ _) (M v _),sq,mul_one]
    simpa [mul_ite] using h

namespace Operators
variable [Fintype J] {d : ℕ} [NeZero d] (A : Operators J V) (f : J → ZMod d → ℝ)

def matrix := A.op f * ((1 : Mat (ZMod d)) ⊗ₖ A.B)

theorem ortho_matrix (m : ℕ) (hd : d = 2*m+1)
    (hg : ∑ j, gram (f j) = (m:ℝ) • (1 : Mat (ZMod d))) :
    A.matrix f * (A.matrix f)ᵀ = (Fintype.card (ZMod d × V) : ℝ) • (1 : Mat (ZMod d × V)) := by
  rw [matrix,transpose_mul,transpose_pair,transpose_one,Matrix.mul_assoc,← Matrix.mul_assoc
    ((1 : Mat (ZMod d)) ⊗ₖ A.B),← mul_kronecker_mul,one_mul,A.ortho,kronecker_smul,
    one_kronecker_one,smul_mul_assoc,one_mul,mul_smul_comm,A.op_ortho f m hd hg,
    smul_smul,Fintype.card_prod,ZMod.card,Nat.cast_mul,mul_comm]

theorem entry (x y : ZMod d) (u v : V) :
    A.matrix f (x,u) (y,v) =
      (if x = y then A.B u v else 0) +
      ((∑ i, f i (x-y) * (A.U i * A.B) u v) -
        ∑ i, f i (y-x) * ((A.U i)ᵀ * A.B) u v) := by
  rw [matrix,op,add_mul,one_mul,Finset.sum_mul,Matrix.add_apply,Matrix.sum_apply,← sum_sub_distrib]
  congr 1
  · simp [kroneckerMap_apply,one_apply,ite_mul]
  · refine sum_congr rfl fun i _ => ?_
    rw [skew,sub_mul,term,transpose_pair,← mul_kronecker_mul,← mul_kronecker_mul,mul_one,mul_one]
    simp [kroneckerMap_apply,circulant_apply]

theorem signs_matrix (m : ℕ) (hd : d = 2*m+1)
    (hs : ∀ w : J → ℝ, (∀ j, |w j| = 1) → supported 1 m (fun x => ∑ j, f j x * w j)) :
    Signs (A.matrix f) := by
  rintro ⟨x,u⟩ ⟨y,v⟩
  rw [A.entry]
  have hp := hs (fun i => (A.U i * A.B) u v) (fun i => A.sign i u v) (x-y)
  have hm := hs (fun i => ((A.U i)ᵀ * A.B) u v) (fun i => A.signT i u v) (y-x)
  dsimp only at hp hm
  by_cases h : x = y
  · subst y
    simp at hp hm
    simp [hp,hm,A.signs _ _]
  · have hz : x-y ≠ 0 := sub_ne_zero.mpr h
    have hx := (ZMod.val_eq_zero (x-y)).not.mpr hz
    have hy := (x-y).val_lt
    have he : (y-x).val = d - (x-y).val := by
      rw [← neg_sub,ZMod.neg_val,if_neg hz]
    rw [if_neg h,zero_add]
    by_cases hl : (x-y).val ≤ m
    · rw [if_pos (by omega)] at hp
      rw [if_neg (by omega),abs_eq_zero] at hm
      rw [hm,sub_zero]
      exact hp
    · rw [if_neg (by omega),abs_eq_zero] at hp
      rw [if_pos (by omega)] at hm
      rw [hp,zero_sub,abs_neg]
      exact hm

end Operators

theorem construct (d m g : ℕ) (hd : d = 2*m+1) (hm : m < 2^(g+1)) :
    ∃ s : ℕ, 1 ≤ s ∧ s ≤ min (2*g+2) (g+5) ∧ Has (d*2^s) := by
  let _ : NeZero d := ⟨by omega⟩
  obtain ⟨J,_,f,hj,hg,hs⟩ := best (d := d) (a := 1) g hm (by omega)
  obtain ⟨X,_,_,⟨A⟩,hX⟩ := supply J
  let p := Fintype.card J
  refine ⟨p+1,by omega,by unfold p; omega,?_⟩
  apply normalize (q := d*2^p) (A.matrix f) (A.signs_matrix f m hd hs) (A.ortho_matrix f m hd hg)
  · rw [Fintype.card_prod,ZMod.card,hX]
  · rw [pow_succ]; ring
  · have : 0 < d := by omega
    positivity

end A57.Witness.Jordan
end
