import Witness.Radicands

/-!
# Uniform size and parity conditions for the quartic seed

The only use of the length of the sign recursion is to bound both
entries of the half-transform at nontrivial frequencies.
-/
set_option autoImplicit false
namespace A57.Witness.Seed
open Signals Word
variable {n : ℕ}

theorem different {x y : ℤ} (h : x % 2 = 1) (he : 306*x^2 = 2*y^2) : False := by
  have hn : ¬IsSquare ((153 : ℕ):ℚ) := by
    rw [Rat.isSquare_natCast_iff]
    rintro ⟨m,hm⟩
    by_cases hl : m ≤ 12
    · nlinarith
    · have : 13 ≤ m := by omega
      nlinarith
  have hx : (x:ℚ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by omega)
  have ht : 153*(x:ℚ)^2 = (y:ℚ)^2 := by
    exact_mod_cast (show 153*x^2 = y^2 by linarith)
  apply hn
  refine ⟨(y:ℚ)/x,?_⟩
  push_cast
  field_simp
  linarith

theorem recover_small (t r : Tag) (x y : ℤ × ℤ) (hx : odd x) (hy : odd y)
    (he : small t x = small r y) : unordered x y ∧ (t = r → ordered x y) := by
  cases t <;> cases r <;> simp only [small,Prod.mk.injEq] at he
  · have h : ordered x y := ⟨by linarith [he.1],by linarith [he.2]⟩
    exact ⟨Or.inl h,fun _ => h⟩
  · exact (different hx.1 he.1).elim
  · exact (different hx.1 he.1).elim
  · exact (different hy.1 he.1.symm).elim
  · have h : ordered x y := ⟨by linarith [he.1],by linarith [he.2]⟩
    exact ⟨Or.inl h,fun _ => h⟩
  · exact ⟨Or.inr (by simp only [ordered,Prod.fst_swap,Prod.snd_swap]; constructor <;> linarith [he.1,he.2]),
      by simp⟩
  · exact (different hy.1 he.1.symm).elim
  · exact ⟨Or.inr (by simp only [ordered,Prod.fst_swap,Prod.snd_swap]; constructor <;> linarith [he.1,he.2]),
      by simp⟩
  · have h : ordered x y := ⟨by linarith [he.2],by linarith [he.1]⟩
    exact ⟨Or.inl h,fun _ => h⟩

structure Normalized (P : Pair n) : Prop where
  parity : P.Odd
  origin : P.val (zero _) = (1,3)
  large : ∃ m : ℤ, P.Bound m ∧ 18 * m < 2^(n+3)+15

namespace Normalized
variable {P : Pair n} (H : Normalized P)

theorem dominates (t : Tag) (q : Word n) (h : Normalized P) :
    (small t (P.val q)).1 < ((2:ℤ)^(n+3)+15)^2 + 81 := by
  obtain ⟨m,bound,h⟩ := h.large
  have lim (x : ℤ) (hx : |x| < m) : 306*x^2 < ((2:ℤ)^(n+3)+15)^2 := by
    have lt : |x| * 18 < (2:ℤ)^(n+3)+15 := by linarith
    have hsq : (|x| * 18)^2 < ((2:ℤ)^(n+3)+15)^2 := by
      exact pow_lt_pow_left₀ lt (by positivity) (by decide)
    rw [mul_pow,sq_abs] at hsq
    nlinarith [sq_nonneg x]
  have h₁ := lim _ (bound q).1
  have h₂ := lim _ (bound q).2
  cases t <;> simp only [small] <;> nlinarith [sq_nonneg (P.val q).1,sq_nonneg (P.val q).2]

def roots (P : Pair n) (p : Word 4) (q : Word n) : ℤ × ℤ :=
  if p = zero _ ∧ q = zero _ then ((2^(n+3)+15)^2+81,(2^(n+3)+15)^2+9)
  else small (tag p) (P.val q)

include H

theorem agreement (E : Word (n+4) → ℤ) (p : Word 4) (q : Word n) :
    Compatible (spectrum P E p q) (roots P p q).1 (roots P p q).2 := by
  by_cases h : p = zero _ ∧ q = zero _
  · obtain ⟨rfl,rfl⟩ := h
    let l : ℤ := 2^(n+3)+15
    have hp : 0 < l := by unfold l; positivity
    have hm : l % 8 = 7 := by unfold l; rw [pow_add]; norm_num
    simp only [spectrum,roots,tag,bias,and_self,↓reduceIte,H.origin]
    have e : (2 : ℤ)^(n+3) = l-15 := by simp [l]
    simpa only [show l-15 = (2:ℤ)^(n+3) from e.symm] using compatible_big l
        (fourier E (join (zero 4) (zero n))) hp hm
  · simp only [spectrum,roots,h,bias,↓reduceIte]
    exact compatible_small _ _ (H.parity q) _

theorem recover (p p' : Word 4) (q q' : Word n)
    (h : roots P p q = roots P p' q') :
    unordered (P.val q) (P.val q') ∧
      (p = p' → ordered (P.val q) (P.val q')) := by
  unfold roots at h
  split at h <;> split at h
  · rename_i he he'
    rw [he.2,he'.2]
    exact ⟨Or.inl ⟨rfl,rfl⟩, fun _ => ⟨rfl,rfl⟩⟩
  · exact ((H.dominates (tag p') q').ne (congrArg Prod.fst h.symm)).elim
  · exact ((H.dominates (tag p) q).ne (congrArg Prod.fst h)).elim
  · obtain ⟨hm,ho⟩ := recover_small _ _ _ _ (H.parity q) (H.parity q') h
    exact ⟨hm,fun e => ho (congrArg tag e)⟩

theorem read (E : Word (n+4) → ℤ) (p p' : Word 4) (q q' : Word n)
    (h : (spectrum P E p q).residue 256 = (spectrum P E p' q').residue 256) :
    256 ∣ fourier E (join p q) - fourier E (join p' q') ∧
    unordered (P.val q) (P.val q') ∧ (p = p' → ordered (P.val q) (P.val q')) := by
  obtain ⟨hs,hm,ha⟩ := (show _ ∧ _ ∧ _ from
    ⟨congrArg Prod.fst h,congrArg (fun r : Block.Key => r.2.1) h,
      congrArg (fun r : Block.Key => r.2.2) h⟩)
  have hrec := (H.agreement _ p q).read (H.agreement _ p' q') hm ha
  refine ⟨?_,H.recover p p' q q' (Prod.ext hrec.1 hrec.2)⟩
  simp only [Block.residue,spectrum,cross] at hs
  omega

end Normalized
end A57.Witness.Seed
