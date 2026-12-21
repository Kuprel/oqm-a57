import Witness.Addressing

/-!
# The lowest seed bit

An extra disjoint slice offsets the constant term of the first
indicator in every comparison with exchanged magnitudes.
-/
set_option autoImplicit false
namespace A57.Witness.Short
open Word Signals Finset Tiles Pivots

def thin : Word 8 → ℤ := (headBits 7 1).carry (fun _ => 1)
def initialSlice := pad (pad (stack (mask 0) thin))

theorem initial_binary : Binary initialSlice :=
  pad_binary (pad_binary (stack_binary (mask_binary 0)
    ((headBits 7 1).binary (fun _ => Or.inr rfl))))

def residue (b : Bool) (x y : Word 4) : ℤ :=
  (if @join 4 4 x y = zero _ then 1 else 0) +
  pm b * (if (parts 1 7 (@join 4 4 x y)).1 = zero 7 then 1 else 0)

theorem initial_sum (a c b : Bool) (x y : Word 4) :
    fourier initialSlice (packet a c b x y) =
      -8 * char (perm x) y + 128 * residue b x y := by
  rw [initialSlice,packet,pad_sum,pad_sum,stack_sum,thin,Slice.transform,
    sum_const,sgn,residue]
  have hm : 2 * fourier (mask 0) (@join 4 4 x y) =
      (if @join 4 4 x y = zero _ then 256 else 0) - 1 * 1 * (16 * char (perm x) y) :=
    mask_sum nil nil x y
  change fourier (mask 0) (@join 4 4 x y) + pm b *
    ((if (parts 1 7 (@join 4 4 x y)).1 = zero 7 then (2:ℤ)^7 else 0) * 1) = _
  split_ifs at hm ⊢ <;> linarith

theorem corrected (b : Bool) (x y : Word 4)
    (h : x = zero 4 → @last 3 y = false) : 2 ∣ residue b x y := by
  have calcAll : ∀ (b : Bool) (x y : Word 4),
      (x = zero 4 → @last 3 y = false) → (2:ℤ) ∣ residue b x y := by decide +kernel
  exact calcAll b x y h

end A57.Witness.Short
