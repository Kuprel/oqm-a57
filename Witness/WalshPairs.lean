import Witness.Exchange

/-!
# A character with a permutation in one argument

Summation over the first word removes all but one frequency. Apply
the same identity with the identity permutation to the address bits.
-/
set_option autoImplicit false
namespace A57.Witness.Short
open Word Finset
variable {m n : ℕ}

theorem sum_join (f : Word (n+m) → ℤ) (a : Word m) (u : Word n) :
    fourier f (join a u) =
      ∑ b, char a b * fourier (fun x => f (join b x)) u := by
  rw [fourier,← Equiv.sum_comp (together n m) (fun z => char (join a u) z * f z),
    Fintype.sum_prod_type]
  simp only [together,Equiv.coe_fn_mk,char_join,parts_join,fourier,mul_sum,mul_assoc]

theorem sum_const (u : Word n) (z : ℤ) :
    fourier (fun _ => z) u = (if u = zero n then (2:ℤ)^n else 0) * z := by
  rw [← orthogonal]
  simp [fourier,sum_mul]

def weave (r : Equiv.Perm (Word n)) (w : Word (n+n)) : ℤ :=
  char (r.symm (parts n n w).2) (parts n n w).1

theorem weave_sum (r : Equiv.Perm (Word n)) (x y : Word n) :
    fourier (weave r) (join x y) = 2^n * char (r x) y := by
  rw [sum_join]
  simp only [fourier,weave,parts_join,mul_sum]
  rw [sum_comm]
  have aux (a b : Word n) :
      char x a * (char y b * char (r.symm b) a) =
      char y b * (char x a * char (r.symm b) a) := by ring
  have eq (b : Word n) : x = r.symm b ↔ r x = b := by rw [← Equiv.apply_eq_iff_eq r,r.apply_symm_apply]
  simp only [aux,← mul_sum,orthogonal,eq]
  simp [mul_ite,Word.symmetric y (r x),mul_comm]

def phase (l : ℕ) (w : Word (8+l+l)) : ℤ :=
  let p := parts (8+l) l w
  let a := parts 8 l p.2
  char p.1 a.1 * weave perm a.2

theorem phase_sign (l : ℕ) (w : Word (8+l+l)) : phase l w = 1 ∨ phase l w = -1 := by
  unfold phase weave
  dsimp only
  generalize (parts (8+l) l w).1 = a
  generalize (parts 8 l (parts (8+l) l w).2).1 = b
  generalize (parts 8 l (parts (8+l) l w).2).2 = x
  rcases char_sign a b with h|h <;>
    rcases char_sign (perm.symm (parts 4 4 x).2) (parts 4 4 x).1 with g|g <;> simp [h,g]

theorem scaled (z : ℤ) (f : Word n → ℤ) (u : Word n) :
    fourier (fun x => z * f x) u = z * fourier f u := by
  simp only [fourier,mul_sum]
  exact sum_congr rfl fun x _ => mul_left_comm _ _ _

theorem phase_sum (p a : Word n) (x y : Word 4) :
    fourier (phase n) (join p (join a (join x y))) =
      2^n * char p a * (16 * char (perm x) y) := by
  rw [sum_join]
  simp only [phase,parts_join]
  have aux (b : Word n) :
      fourier (fun w => char b (parts 8 n w).1 * weave perm (parts 8 n w).2)
        (join a (join x y)) = (if a = b then (2:ℤ)^n else 0) * (16 * char (perm x) y) := by
    rw [sum_join,← orthogonal,sum_mul]
    refine sum_congr rfl fun c _ => ?_
    simp only [parts_join,scaled,weave_sum]
    ring
  simp [aux,ite_mul,mul_assoc,mul_left_comm]

def mask (l : ℕ) (w : Word (8+l+l)) : ℤ := if phase l w = -1 then 1 else 0

theorem mask_binary (l : ℕ) : Pivots.Binary (mask l) := by
  intro x
  unfold mask
  split <;> simp

theorem mask_sum (p a : Word n) (x y : Word 4) :
    2 * fourier (mask n) (join p (join a (join x y))) =
    (if join p (join a (join x y)) = zero _ then (2:ℤ)^(8+n+n) else 0) -
    2^n * char p a * (16 * char (perm x) y) := by
  have eq (w : Word (8+n+n)) : 2 * mask n w = 1 - phase n w := by
    rcases phase_sign n w with h|h <;> norm_num [mask,h]
  rw [← scaled,← phase_sum]
  simp only [eq]
  have h (u : Word (8+n+n)) :
      fourier (fun w => 1 - phase n w) u = fourier (fun _ => 1) u - fourier (phase n) u :=
    by simp only [fourier,mul_sub,sum_sub_distrib]
  rw [h,sum_const,mul_one]

end A57.Witness.Short
