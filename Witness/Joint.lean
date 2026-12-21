import Witness.Header

/-!
# Signed auxiliary cylinders

The two auxiliary bits carry a zero test and two translated signs. An
independent bent sign on the suffix pair sets the power of two.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset
namespace Double
variable {r c : ℕ}

variable {a : ℕ}

def base (a : ℕ) := (a+6)/2
def depth (a : ℕ) : Label c → ℕ
  | none => base a - 1
  | some i => base a + 1 + i.val

def free (a : ℕ) (l : Label c) := 2*depth a l - a

theorem depth_eq (a : ℕ) (l : Label c) : free a l + a = 2 * depth a l := by
  cases l <;> unfold free <;> simp only [depth,base] <;> omega

theorem three_free (a : ℕ) (l : Label c) : 3 ≤ free a l := by
  cases l <;> unfold free <;> simp only [depth,base] <;> omega

theorem free_width (hc : c ≤ 3) (a : ℕ) (l : Label c) :
    free a l + margin l ≤ 18 := by
  cases l <;> simp only [free,depth,base,margin,Option.map]
  · simp; omega
  · simp only [Option.some.injEq]
    split <;> omega

def paired (a : ℕ) (l : Label c) : Bend (Word a × Word (free a l)) (depth a l) :=
  flatSign _ (depth_eq a l)

def marker : Label c → Aux → ℤ
  | none, _ => 1
  | some i, t => auxSign.f (Word.add (parts c 2 (offset i)).1 t)

theorem marker_abs (l : Label c) (t : Aux) : |marker l t| = 1 := by
  cases l <;> simp [marker,auxSign.unit]

def secondaryMask (l : Label c) (x : Region a (free a l)) :=
  (paired a l).f x.1 * marker l x.2

theorem secondaryMask_abs (l : Label c) (x : Region a (free a l)) :
    |secondaryMask l x| = 1 := by
  rw [secondaryMask,abs_mul,(paired a l).unit,marker_abs,mul_one]

def multiplier (t : Aux) : Label c → ℤ
  | none => delta t
  | some i => 2 * 2^i.val * char t (parts c 2 (offset i)).1

theorem W_secondaryMask (l : Label c) (u : Region a (free a l)) :
    W (secondaryMask l) u = 2 * 2^(base a) * auxSign.dual u.2 *
      ((paired a l).dual u.1 * multiplier u.2 l) := by
  unfold secondaryMask
  rw [W_prod,(paired a l).transform]
  cases l with
  | none =>
    have hw : W (marker (none : Label c)) u.2 = 4*delta u.2 := W_aux _
    rw [hw,multiplier]
    simp only [depth]
    have e : base a = base a - 1 + 1 := by unfold base; omega
    rw [show (2:ℤ)^base a = 2^(base a - 1) * 2 by conv_lhs => rw [e,pow_succ]]
    linear_combination -4 * 2^(base a - 1) * (paired a (none : Label c)).dual u.1 *
      aux_delta u.2
  | some i =>
    have hw : W (marker (some i)) u.2 =
        char u.2 (parts c 2 (offset i)).1 * W auxSign.f u.2 := W_translate auxSign.f (parts c 2 (offset i)).1 u.2
    rw [hw,auxSign.transform,multiplier]
    simp only [depth,pow_add,pow_succ]
    ring

end Double
end A57.Witness
end
