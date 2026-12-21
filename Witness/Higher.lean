import Witness.Addressing

/-!
# The three higher seed bits

For these slices the constant parts are divisible by 256. Each
remaining sign involves the seed bits already read and the address.
-/
set_option autoImplicit false
namespace A57.Witness.Short
open Word Signals Tiles Pivots
variable {l t : ℕ}

def higher (l t : ℕ) :=
  ((tailBits (8+l) t).prepend l).carry (mask l)

theorem higher_binary (l t : ℕ) : Binary (higher l t) :=
  Slice.binary _ (mask_binary _)

theorem higher_sum (h : 1 ≤ l) (p a : Word l) (z : Word t) (x y : Word 4) :
    ∃ q : ℤ,
    fourier (higher l t) (join p (join z (join a (join x y)))) =
      -8 * (2:ℤ)^l * char p a * char (perm x) y + 256*q := by
  rw [higher,Slice.transform]
  simp only [Slice.prepend,tailBits,parts_join]
  have hm := mask_sum p a x y
  have hd : (512:ℤ) ∣ (2:ℤ)^(8+l+l) :=
    pow_dvd_pow (2:ℤ) (show 9 ≤ 8+l+l by omega)
  obtain ⟨q,hq⟩ := hd
  split at hm
  · exact ⟨q,by linarith⟩
  · exact ⟨0,by linarith⟩

def bits (a b c d : Bool) : Word 4 := bit a (bit b (bit c (bit0 d)))

theorem all_bits (x : Word 4) : ∃ a b c d, x = bits a b c d := by
  cases x
  rename_i a x
  cases x
  rename_i b x
  cases x
  rename_i c x
  cases x
  rename_i d x
  cases x
  exact ⟨a,b,c,d,rfl⟩

def digit (a c b : Bool) : Word 4 → ℤ
  | bit s (bit r (bit q (bit p nil))) =>
    pm p + 2 * pm q * sign p b + 4 * pm r * (sign q c * sign p b) +
    8 * pm s * (sign r a * (sign q c * sign p b))

theorem digit_odd : ∀ (a c b : Bool) (p : Word 4), digit a c b p % 2 = 1 := by
  decide +kernel

theorem digit_inj : ∀ (a c b : Bool) (p q : Word 4),
    32 ∣ digit a c b p - digit a c b q → p = q := by
  decide +kernel

end A57.Witness.Short
