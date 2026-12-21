import A57.Spin.Plane

/-!
# The matching matrices and their eigenvalues
-/
set_option autoImplicit false
noncomputable section
namespace A57.Spin
open Finset Matrix
open scoped Classical

open scoped ComplexConjugate
variable {l : ℕ}

/-- The sign at one of the four positions of a matching. -/
def signAt (x : Bits l) (d b : Bool) : Dir l → ℤ
  | none => if d = b then pm d else 1
  | some i => if d = b then 1 else -pm d * pm (x i)

theorem sign_abs (x : Bits l) (d b : Bool) (i : Dir l) : |signAt x d b i| = 1 := by
  cases i <;> by_cases h : d = b <;> simp [signAt,h,abs_mul]

theorem sign_symm (x : Bits l) (d b : Bool) (i : Dir l) :
    signAt (hop x i) b d i = signAt x d b i := by
  cases i with
  | none => cases d <;> cases b <;> rfl
  | some i =>
    cases d <;> cases b <;> cases h : x i <;> simp [signAt,hop,h,pm]

def coefficient (h : Bool) (v : Side l) (i : Dir l) (b : Bool) : ℤ :=
  signAt v.1 v.2 b i * (if v.2 = b then 1 else pm h * step (code l i))

def act (h : Bool) (x : Bits l) (z : ℂ) : Dir l → ℂ
  | none => rotor (code l none) h * conj z
  | some i => rotor (code l (some i)) (h ^^ x i) * z

theorem pm_xor (a b : Bool) : pm (a ^^ b) = pm a * pm b := by cases a <;> cases b <;> decide

theorem act_coord (h : Bool) (v : Side l) (i : Dir l) (z : ℂ) :
    (∑ b, (coefficient h v i b : ℝ) * coord z b) = coord (act h v.1 z i) v.2 := by
  rcases v with ⟨x,d⟩
  rw [Fintype.sum_bool]
  cases i <;> cases d <;>
    simp [act,coord,coefficient,signAt,pm_xor,Complex.mul_re,Complex.mul_im,
      rotor_im,rotor_re,show pm true = -1 by rfl,show pm false = 1 by rfl] <;> ring_nf
  simp

theorem act_spinor (h : Bool) (x : Bits l) (t : Side l) (i : Dir l) :
    act h x (spinor h (hop x i) t) i =
      ((length (code l i) * (high i t : ℝ) : ℝ) : ℂ) * spinor h x t := by
  rw [Complex.ofReal_mul,Complex.ofReal_intCast,mul_assoc]
  cases i with
  | none =>
    rw [← plane_all,hop,act,← mul_assoc,unit_scaled]
  | some i =>
    rw [← plane_move,hop,act,← mul_assoc,unit_scaled]

theorem action (h : Bool) (v t : Side l) (i : Dir l) :
    (∑ b, (coefficient h v i b : ℝ) * amplitude h (hop v.1 i,b) t) =
      length (code l i) * (high i t : ℝ) * amplitude h v t := by
  simp only [amplitude]
  rw [act_coord,act_spinor,coord_mul]

def uniform (v t : Side l) : ℝ :=
  (wal v.1 t.1 : ℝ) * (if v.2 then (pm t.2 : ℝ) else 1)

@[simp] theorem uniform_sq (v t : Side l) : uniform v t ^ 2 = 1 := by
  rw [uniform,mul_pow,← Int.cast_pow,wal_sq]
  split <;> simp [← Int.cast_pow]

theorem low_move (v t : Side l) (i : Dir l) :
    uniform (hop v.1 i,v.2) t = low i t * uniform v t := by
  simp only [uniform,wal_hop,Int.cast_mul,mul_assoc]

theorem low_flip (v t : Side l) (i : Dir l) :
    uniform (hop v.1 i,!v.2) t = low i t * (pm t.2 : ℝ) * uniform v t := by
  rcases v with ⟨x,d⟩
  have ht : (pm t.2 : ℝ)^2 = 1 := by exact_mod_cast pm_sq _
  cases d <;> simp [uniform,wal_hop]
  · ring
  · linear_combination - (low i t : ℝ) * wal x t.1 * ht

theorem flat_action (v t : Side l) (i : Dir l) (f : Bool → ℤ) :
    (∑ b, (f (v.2 ^^ b) : ℝ) * uniform (hop v.1 i,b) t) =
      ((low i t * f false + low i t * pm t.2 * f true : ℤ) : ℝ) * uniform v t := by
  have he : (∑ b, (f (v.2 ^^ b) : ℝ) * uniform (hop v.1 i,b) t) =
      (f false : ℝ) * uniform (hop v.1 i,v.2) t +
      (f true : ℝ) * uniform (hop v.1 i,!v.2) t := by
    rw [Fintype.sum_bool]
    cases hx : v.2 <;> simp [add_comm]
  rw [he,low_move,low_flip]
  push_cast
  ring

end A57.Spin
end
