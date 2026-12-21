import Witness.Placement

/-!
# Walsh sums on products of binary spaces

Products are only a change of coordinates. Packing them into words lets
us use exactly the same lifting theorem for the two-copy construction.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset

namespace Double

class Cube (X : Type) where
  dim : ℕ
  pack : X ≃ Word dim

export Cube (dim pack)

instance (n : ℕ) : Cube (Word n) := ⟨n,Equiv.refl _⟩

variable {X Y : Type} [Cube X] [Cube Y]

instance : Cube (X × Y) where
  dim := dim Y + dim X
  pack := (Equiv.prodCongr pack pack).trans (together _ _)

def orig (X : Type) [Cube X] : X := pack.symm (zero _)
def phase (u x : X) : ℤ := char (pack u) (pack x)

@[simp] theorem orig_word (n : ℕ) : orig (Word n) = zero n := rfl

@[simp] theorem orig_prod : orig (X × Y) = (orig X,orig Y) := by
  change (pack.symm (parts (dim Y) (dim X) (zero _)).1,
          pack.symm (parts (dim Y) (dim X) (zero _)).2) = _
  rw [parts_zero]
  rfl

@[simp] theorem phase_word {n : ℕ} (u x : Word n) : phase u x = char u x := rfl

@[simp] theorem phase_prod (u x : X × Y) :
    phase u x = phase u.1 x.1 * phase u.2 x.2 := by
  change char (join (pack u.1) (pack u.2)) (join (pack x.1) (pack x.2)) = _
  rw [char_join,parts_join]
  rfl

@[simp] theorem phase_abs (u x : X) : |phase u x| = 1 := by
  unfold phase
  rcases char_sign (pack u) (pack x) with h|h <;> simp [h]

@[simp] theorem phase_zero (u : X) : phase u (orig X) = 1 := by
  rw [phase,orig,Equiv.apply_symm_apply,Word.symmetric,at_zero]

@[simp] theorem char_end {n : ℕ} (u : Word n) : char u (zero n) = 1 := by
  rw [Word.symmetric,at_zero]

@[simp] theorem char_abs {n : ℕ} (u x : Word n) : |char u x| = 1 := phase_abs u x

variable [Fintype X] [Fintype Y]

def W (f : X → ℤ) (u : X) := ∑ x, phase u x * f x

theorem W_pack (f : X → ℤ) (u : Word (dim X)) :
    fourier (fun x => f (pack.symm x)) u = W f (pack.symm u) := by
  rw [fourier,← Equiv.sum_comp pack (fun x => char u x * f (pack.symm x))]
  simp [W,phase]

theorem W_word {n : ℕ} (f : Word n → ℤ) (u : Word n) : W f u = fourier f u := rfl

theorem W_add (f g : X → ℤ) (u : X) :
    W (fun x => f x + g x) u = W f u + W g u := by
  simp only [W,mul_add,sum_add_distrib]

theorem W_sub (f g : X → ℤ) (u : X) :
    W (fun x => f x - g x) u = W f u - W g u := by
  simp only [W,mul_sub,sum_sub_distrib]

theorem W_smul (a : ℤ) (f : X → ℤ) (u : X) :
    W (fun x => a * f x) u = a * W f u := by
  rw [W,W,mul_sum]
  exact sum_congr rfl fun x _ => mul_left_comm _ _ _

theorem W_sum {I : Type} [Fintype I] (f : I → X → ℤ) (u : X) :
    W (fun x => ∑ i, f i x) u = ∑ i, W (f i) u := by
  simp only [W,mul_sum]
  rw [sum_comm]

theorem W_prod (f : X → ℤ) (g : Y → ℤ) (u : X × Y) :
    W (fun x => f x.1 * g x.2) u = W f u.1 * W g u.2 := by
  simp only [W,Fintype.sum_prod_type,phase_prod,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem W_pair (f : X × Y → ℤ) (u : X × Y) :
    W f u = ∑ x, phase u.1 x * W (fun y => f (x,y)) u.2 := by
  simp only [W,Fintype.sum_prod_type,phase_prod,mul_sum,mul_assoc]

theorem W_swap (f : X × Y → ℤ) (u : X × Y) :
    W f u = W (fun y : Y × X => f (y.2,y.1)) (u.2,u.1) := by
  simp only [W,Fintype.sum_prod_type,phase_prod]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem W_one [DecidableEq X] (u : X) :
    W (fun _ => 1) u = if u = orig X then (2:ℤ)^(dim X) else 0 := by
  have h := orthogonal (pack u) (zero _)
  rw [← Equiv.sum_comp pack (fun x => char (pack u) x * char (zero _) x)] at h
  simpa only [W,phase,orig,at_zero,Equiv.eq_symm_apply] using h

def pulse [DecidableEq X] (x : X) (y : X) : ℤ := if y = x then 1 else 0

@[simp] theorem W_pulse [DecidableEq X] (x u : X) : W (pulse x) u = phase u x := by
  simp [W,pulse,mul_ite]

theorem W_phase [DecidableEq X] (x u : X) :
    W (phase x) u = if u = x then (2:ℤ)^(dim X) else 0 := by
  have h := orthogonal (pack u) (pack x)
  rw [← Equiv.sum_comp pack (fun y => char (pack u) y * char (pack x) y)] at h
  simpa only [W,phase,Equiv.apply_eq_iff_eq] using h

end Double
end A57.Witness
end
