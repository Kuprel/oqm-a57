import A57.Spin.Gauge

/-!
# Real eigenvectors from complex coordinates
-/
set_option autoImplicit false
noncomputable section
namespace A57.Spin
open Finset Matrix
open scoped Classical

open scoped ComplexConjugate
variable {l : ℕ}

def quarter (b : Bool) : ℂ := if b then Complex.I else 1

theorem quarter_sq (b : Bool) : quarter b ^ 2 = (pm b : ℂ) := by
  cases b <;> simp [pm,quarter]

theorem quarter_conj (b : Bool) : conj (quarter b) = (pm b : ℂ) * quarter b := by
  cases b <;> simp [pm,quarter]

theorem quarter_norm (b : Bool) : Complex.normSq (quarter b) = 1 := by
  cases b <;> simp [quarter]

def spinor (h : Bool) (x : Bits l) (t : Side l) :=
  (wal x t.1 : ℂ) * adjust h x * half (start l h) * quarter t.2

theorem wal_norm (x a : Bits l) : Complex.normSq (wal x a : ℂ) = 1 := by
  rw [← Rat.cast_intCast,← Complex.ofReal_ratCast,Complex.normSq_ofReal,Rat.cast_intCast,← sq]
  exact_mod_cast wal_sq x a

theorem spinor_norm (h : Bool) (x : Bits l) (t : Side l) :
    Complex.normSq (spinor h x t) = 1 := by
  simp only [spinor,map_mul,wal_norm,adjust_norm,half_norm (start_norm _ _),
    quarter_norm,one_mul]

theorem spinor_sq (h : Bool) (x : Bits l) (t : Side l) :
    spinor h x t ^ 2 = pm t.2 * target h x := by
  have hw : (wal x t.1 : ℂ)^2 = 1 := by exact_mod_cast wal_sq x t.1
  simp only [spinor,mul_pow,hw,one_mul,quarter_sq,half_sq,squared,mul_comm (target h x)]

theorem plane_move (h : Bool) (x : Bits l) (t : Side l) (i : Fin l) :
    unitTurn (code l (some i)) (h ^^ x i) * spinor h (changeBit i x) t =
      (high (some i) t : ℂ) * spinor h x t := by
  rw [spinor,spinor,wal_flip,Int.cast_mul,high,← transport h x i]
  ring

theorem half_conj (z : ℂ) (hz : Complex.normSq z = 1) : z * conj (half z) = half z := by
  calc
    _ = (half z)^2 * conj (half z) := by rw [half_sq]
    _ = half z := by rw [sq,mul_assoc,cancel_conj (half_norm hz),mul_one]

theorem plane_all (h : Bool) (x : Bits l) (t : Side l) :
    unitTurn (code l none) h * conj (spinor h (negate x) t) =
      (high none t : ℂ) * spinor h x t := by
  simp only [spinor,map_mul,wal_negate,Int.cast_mul,map_intCast,quarter_conj,high]
  calc
    _ = ((parity t.1 : ℂ) * wal x t.1 * (unitTurn (code l none) h *
        conj (adjust h (negate x)))) * conj (half (start l h)) *
        ((pm t.2 : ℂ) * quarter t.2) := by ring
    _ = _ := by
      rw [transport_all,mul_assoc _ (adjust h x * start l h),mul_assoc (adjust h x),
        half_conj _ (start_norm _ _)]
      ring

def coord (z : ℂ) (d : Bool) : ℝ := if d then z.im else z.re

theorem coord_pair (z : ℂ) (h : Complex.normSq z = 1) :
    ∑ b, coord z b ^ 2 = 1 := by
  rw [Fintype.sum_bool,add_comm]
  simpa [coord,sq,Complex.normSq_apply] using h

theorem coord_square (z : ℂ) (d : Bool) (h : Complex.normSq z = 1) :
    2 * coord z d ^ 2 = 1 + (pm d : ℝ) * (z^2).re := by
  rw [Complex.normSq_apply] at h
  cases d <;> simp [coord,pm,sq] <;> linarith

theorem coord_mul (z : ℂ) (d : Bool) (r : ℝ) :
    coord (r * z) d = r * coord z d := by
  cases d <;> simp [coord]

def amplitude (h : Bool) (v t : Side l) := coord (spinor h v.1 t) v.2

theorem profile (h : Bool) (v t : Side l) :
    2 * amplitude h v t ^ 2 = 1 + (pm t.2 : ℝ) * level v := by
  rw [amplitude,coord_square _ _ (spinor_norm _ _ _),spinor_sq,level]
  rw [← Complex.ofReal_intCast,Complex.re_ofReal_mul,target_re]
  ring

end A57.Spin
end
