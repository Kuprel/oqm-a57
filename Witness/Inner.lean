import Witness.Correction
import Witness.Higher

/-!
# One binary set on fifteen bits

The address comes first, then four signed digits sharing a common
factor. A possible multiple of 128 is handled separately.
-/
set_option autoImplicit false
namespace A57.Witness.Short
open Word Signals Tiles Pivots

def inner : Word 15 → ℤ :=
  stack (stack (stack (stack address initialSlice) (higher 1 2)) (higher 2 1)) (higher 3 0)

theorem inner_binary : Binary inner :=
  stack_binary (stack_binary (stack_binary (stack_binary address_binary initial_binary)
    (higher_binary _ _)) (higher_binary _ _)) (higher_binary _ _)

theorem inner_zero : inner (zero 15) = 0 := by
  change first (zero 9) = 0
  decide

def measure (p : Word 4) (a c b : Bool) (x y : Word 4) : ℤ :=
  fourier inner (join p (packet a c b x y))

theorem formula (p : Word 4) (a c b : Bool) (x y : Word 4) :
    ∃ q : ℤ, measure p a c b x y = pre a c b x -
        8 * digit a c b p * char (perm x) y +
        128 * pm (@last 3 p) * residue b x y + 256*q := by
  obtain ⟨s,r,v,u,rfl⟩ := all_bits p
  obtain ⟨i,h₁⟩ := higher_sum (l := 1) (by decide) (bit0 u) (bit0 b) (bit a (bit0 c)) x y
  obtain ⟨j,h₂⟩ := higher_sum (l := 2) (by decide) (bit v (bit0 u))
    (bit c (bit0 b)) (bit0 a) x y
  obtain ⟨k,h₃⟩ := higher_sum (l := 3) (by decide) (bit r (bit v (bit0 u)))
    (bit a (bit c (bit0 b))) nil x y
  refine ⟨pm v*i + pm r*j + pm s*k,?_⟩
  simp only [measure,inner,bits,bit0,join,stack_sum,sgn,digit,last]
  rw [address_sum,initial_sum]
  simp only [bit0,join,char,mul_one] at h₁ h₂ h₃
  rw [packet,h₁,h₂,h₃]
  ring

theorem lower (p : Word 4) (a c b : Bool) (x y : Word 4) :
    16 ∣ measure p a c b x y - pre a c b x - 8 := by
  obtain ⟨q,hq⟩ := formula p a c b x y
  have ho := digit_odd a c b p
  generalize residue b x y = z at hq
  cases he : @last 3 p <;> rcases char_sign (perm x) y with h|h <;>
    rw [he,h] at hq <;> simp only [pm,Bool.false_eq_true,↓reduceIte] at hq <;> omega

theorem recover_seed (p q : Word 4) (a c b : Bool) (x y z : Word 4)
    (h : 256 ∣ measure p a c b x y - measure q a c b x z)
    (hs : char (perm x) y = char (perm x) z)
    (hr : 2 ∣ residue b x y - residue b x z) : p = q := by
  apply digit_inj a c b
  obtain ⟨i,hi⟩ := formula p a c b x y
  obtain ⟨j,hj⟩ := formula q a c b x z
  rw [hi,hj,hs] at h
  cases he : @last 3 p <;> cases hf : @last 3 q <;> rcases char_sign (perm x) z with hc|hc <;>
    rw [he,hf,hc] at h <;> simp only [pm,Bool.false_eq_true,↓reduceIte] at h <;> omega

end A57.Witness.Short
