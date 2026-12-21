import Witness.Windows

/-!
# A single four-bit permutation

The table also permits an arbitrary switch in the low bit when the
incoming sign stays negative through all three recorded ordinary steps.
This allows us to ignore the number of intervening pairs.
-/
set_option autoImplicit false
namespace A57.Witness.Short
open Word Signals
variable {n : ℕ}

def toggle (v : Bool) : Word (n+1) → Word (n+1)
  | bit b x => bit (b ^^ v) x

def table : Word 4 → Word 4
  | bit false (bit false (bit false (bit false (nil)))) => bit false (bit true (bit false (bit false (nil))))
  | bit false (bit false (bit false (bit true (nil)))) => bit false (bit false (bit true (bit false (nil))))
  | bit false (bit false (bit true (bit false (nil)))) => bit true (bit true (bit true (bit true (nil))))
  | bit false (bit false (bit true (bit true (nil)))) => bit false (bit false (bit true (bit true (nil))))
  | bit false (bit true (bit false (bit false (nil)))) => bit true (bit true (bit false (bit false (nil))))
  | bit false (bit true (bit false (bit true (nil)))) => bit false (bit true (bit false (bit true (nil))))
  | bit false (bit true (bit true (bit false (nil)))) => bit true (bit true (bit false (bit true (nil))))
  | bit false (bit true (bit true (bit true (nil)))) => bit true (bit false (bit false (bit true (nil))))
  | bit true (bit false (bit false (bit false (nil)))) => bit true (bit false (bit false (bit false (nil))))
  | bit true (bit false (bit false (bit true (nil)))) => bit true (bit false (bit true (bit false (nil))))
  | bit true (bit false (bit true (bit false (nil)))) => bit false (bit false (bit false (bit false (nil))))
  | bit true (bit false (bit true (bit true (nil)))) => bit true (bit false (bit true (bit true (nil))))
  | bit true (bit true (bit false (bit false (nil)))) => bit false (bit false (bit false (bit true (nil))))
  | bit true (bit true (bit false (bit true (nil)))) => bit false (bit true (bit true (bit true (nil))))
  | bit true (bit true (bit true (bit false (nil)))) => bit true (bit true (bit true (bit false (nil))))
  | bit true (bit true (bit true (bit true (nil)))) => bit false (bit true (bit true (bit false (nil))))

def inverse : Word 4 → Word 4
  | bit false (bit false (bit false (bit false (nil)))) => bit true (bit false (bit true (bit false (nil))))
  | bit false (bit false (bit false (bit true (nil)))) => bit true (bit true (bit false (bit false (nil))))
  | bit false (bit false (bit true (bit false (nil)))) => bit false (bit false (bit false (bit true (nil))))
  | bit false (bit false (bit true (bit true (nil)))) => bit false (bit false (bit true (bit true (nil))))
  | bit false (bit true (bit false (bit false (nil)))) => bit false (bit false (bit false (bit false (nil))))
  | bit false (bit true (bit false (bit true (nil)))) => bit false (bit true (bit false (bit true (nil))))
  | bit false (bit true (bit true (bit false (nil)))) => bit true (bit true (bit true (bit true (nil))))
  | bit false (bit true (bit true (bit true (nil)))) => bit true (bit true (bit false (bit true (nil))))
  | bit true (bit false (bit false (bit false (nil)))) => bit true (bit false (bit false (bit false (nil))))
  | bit true (bit false (bit false (bit true (nil)))) => bit false (bit true (bit true (bit true (nil))))
  | bit true (bit false (bit true (bit false (nil)))) => bit true (bit false (bit false (bit true (nil))))
  | bit true (bit false (bit true (bit true (nil)))) => bit true (bit false (bit true (bit true (nil))))
  | bit true (bit true (bit false (bit false (nil)))) => bit false (bit true (bit false (bit false (nil))))
  | bit true (bit true (bit false (bit true (nil)))) => bit false (bit true (bit true (bit false (nil))))
  | bit true (bit true (bit true (bit false (nil)))) => bit true (bit true (bit true (bit false (nil))))
  | bit true (bit true (bit true (bit true (nil)))) => bit false (bit false (bit true (bit false (nil))))

def perm : Equiv.Perm (Word 4) where
  toFun := table
  invFun := inverse
  left_inv := by unfold Function.LeftInverse; decide +kernel
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide +kernel

def last : {n : ℕ} → Word (n+1) → Bool
  | 0, bit b nil => b
  | n+1, bit _ w => @last n w

def difference : {m : ℕ} → Bool → Word (m+1) → Bool → Word (m+1)
  | 0, d, bit k nil, h => bit0 (if d then h else k)
  | m+1, d, bit k x, h => bit (k ^^ d) (@difference m (d && k) x h)

def clear : {m : ℕ} → Bool → Word (m+1) → Bool
  | 0, d, bit k nil => !(d || k)
  | m+1, d, bit k x => @clear m (d && k) x

theorem comparison {d : Bool} {k y z : Word (n+1)} (he : @change n d k y z) :
    (∃ h, z = add y (@difference n d k h)) ∧
    (@clear n d k = true → @last n y = false ∧ @last n z = false) := by
  induction n generalizing d with
  | zero =>
    cases k
    rename_i a k
    cases k
    cases y
    rename_i b y
    cases y
    cases z
    rename_i c z
    cases z
    cases a <;> cases b <;> cases c <;> cases d <;>
      first | decide | simp [change] at he
  | succ n ih =>
    cases k
    rename_i a k
    cases y
    rename_i b y
    cases z
    rename_i c z
    rw [change] at he
    obtain ⟨⟨h,rfl⟩,hc⟩ := ih he.2
    refine ⟨⟨h,?_⟩,hc⟩
    simp only [difference,add,he.1,Bool.xor_assoc]

theorem test : ∀ (k : Word 4) (v h : Bool),
    char (perm (toggle v k)) (@difference 3 (!v) k h) = 1 ∧
    (toggle v k = zero _ → @clear 3 (!v) k = true) := by
  decide +kernel

theorem invariant (k : Word 4) (v : Bool) (y z : Word 4)
    (he : @change 3 (!v) k y z) :
    char (perm (toggle v k)) y = char (perm (toggle v k)) z ∧
      (toggle v k = zero _ → @last 3 y = false ∧ @last 3 z = false) := by
  obtain ⟨⟨h,rfl⟩,hc⟩ := comparison he
  obtain ⟨hs,he⟩ := test k v h
  exact ⟨by rw [multiplicative,hs,mul_one],fun e => hc (he e)⟩

end A57.Witness.Short
