import Witness.Coordinates
import Witness.WalshPairs

/-!
# Three sign readings at the start of the transform

Each of the next two indicators has a fixed power of two dividing
every coefficient, and no larger common power at any frequency.
-/
set_option autoImplicit false
namespace A57.Witness.Short
open Word Signals Finset Tiles Pivots
variable {m n : ℕ}

/-- Keep the leading n bits in the frequency domain. -/
def headBits (n m : ℕ) : Slice n (m+n) where
  place x := join x (zero m)
  read u := (parts m n u).1
  inj := by
    intro x y h
    have e := congrArg (parts m n) h
    simpa using e
  origin := by
    have e := @whole m n (zero (m+n))
    simpa only [parts_zero] using e
  dual u x := by
    rw [char_join,Word.symmetric _ (zero m),at_zero,mul_one]

/-- Keep the trailing n bits in the frequency domain. -/
def tailBits (n m : ℕ) : Slice n (n+m) where
  place x := join (zero m) x
  read u := (parts n m u).2
  inj := by
    intro x y h
    have e := congrArg (parts n m) h
    simpa using e
  origin := by
    have e := @whole n m (zero (n+m))
    simpa only [parts_zero] using e
  dual u x := by
    rw [char_join,Word.symmetric _ (zero m),at_zero,one_mul]

theorem stack_binary {f g : Word n → ℤ} (hf : Binary f) (hg : Binary g) :
    Binary (stack f g) := by
  intro w
  cases w with
  | bit b w => cases b; exact hf w; exact hg w

theorem pad_binary {f : Word n → ℤ} (hf : Binary f) : Binary (pad f) :=
  stack_binary hf (fun _ => Or.inl rfl)

def address : Word 11 → ℤ :=
  stack (stack first (pad ((headBits 4 4).carry (minus 1))))
    ((headBits 6 4).carry (minus 2))

theorem address_binary : Binary address :=
  stack_binary (stack_binary (fun w => by unfold first; split <;> simp)
    (pad_binary ((headBits 4 4).binary (minus_level 1).1)))
    ((headBits 6 4).binary (minus_level 2).1)

def six (c b : Bool) (x : Word 4) : Word 6 := bit c (bit b x)

def pre (a c b : Bool) (x : Word 4) : ℤ :=
  pm b + pm c * fourier (minus 1) x + pm a * fourier (minus 2) (six c b x)

theorem sgn (b : Bool) : sign b true = pm b := by cases b <;> decide

theorem address_sum (a c b : Bool) (x y : Word 4) :
    fourier address (packet a c b x y) = pre a c b x := by
  rw [address,packet,stack_sum,stack_sum,first_sum,pad_sum,Slice.transform,Slice.transform]
  simp only [pre,six,sgn,headBits,parts,parts_join]

theorem low_bit (a c b a' c' b' : Bool) (x x' : Word 4)
    (h : 16 ∣ pre a c b x - pre a' c' b' x') : b = b' := by
  obtain ⟨_,g⟩ := (minus_level 1).2 x
  obtain ⟨_,g'⟩ := (minus_level 1).2 x'
  obtain ⟨_,z⟩ := (minus_level 2).2 (six c b x)
  obtain ⟨_,z'⟩ := (minus_level 2).2 (six c' b' x')
  rw [pre,pre,g,g',z,z'] at h
  cases a <;> cases c <;> cases b <;> cases a' <;> cases c' <;> cases b' <;>
    first | rfl | simp only [pm,Bool.false_eq_true,↓reduceIte] at h; omega

theorem next_bits (a c b a' c' : Bool) (x : Word 4)
    (h : 16 ∣ pre a c b x - pre a' c' b x) : a = a' ∧ c = c' := by
  obtain ⟨_,g⟩ := (minus_level 1).2 x
  obtain ⟨_,z⟩ := (minus_level 2).2 (six c b x)
  obtain ⟨_,z'⟩ := (minus_level 2).2 (six c' b x)
  have he : c = c' := by
    rw [pre,pre,g,z,z'] at h
    cases a <;> cases c <;> cases a' <;> cases c' <;>
      first | rfl | simp only [pm,Bool.false_eq_true,↓reduceIte] at h; omega
  subst c'
  refine ⟨?_,rfl⟩
  rw [pre,pre,z] at h
  cases a <;> cases a' <;> first | rfl | simp only [pm,Bool.false_eq_true,↓reduceIte] at h; omega

end A57.Witness.Short
