import A57.Spin.Translate
import A57.TwoLayer.Data

/-!
# Rules for the integer eigenvalues of the three tables
-/
set_option autoImplicit false
noncomputable section
namespace A57.TwoLayer
open Finset Matrix
open scoped Classical

open SpectralMixing A57.Witness A57.Witness.Word A57.Witness.Double
variable {X : Type} [Fintype X] [DecidableEq X]

variable {F : Frame X} {S T : Table X} {a b : X → ℤ}

theorem Reads.plus (hS : Reads F S a) (hT : Reads F T b) :
    Reads F (fun x y => S x y + T x y) (fun u => a u + b u) := by
  intro x u
  simp only [Int.cast_add,add_mul,sum_add_distrib,hS x u,hT x u,mul_add]

theorem Reads.minus (hS : Reads F S a) (hT : Reads F T b) :
    Reads F (fun x y => S x y - T x y) (fun u => a u - b u) := by
  intro x u
  simp only [Int.cast_sub,sub_mul,sum_sub_distrib,hS x u,hT x u,mul_sub]

theorem Reads.scale (c : ℤ) (hS : Reads F S a) :
    Reads F (fun x y => c*S x y) (fun u => c*a u) := by
  intro x u
  simp only [Int.cast_mul,mul_assoc,← mul_sum,hS x u]
  ring

theorem Reads.diagonal (F : Frame X) (c : ℤ) :
    Reads F (fun x y => if x=y then c else 0) (fun _ => c) := by
  intro x u
  simp [ite_mul,mul_comm]

theorem Reads.congr (hS : Reads F S a) (h : ∀ u, a u = b u) : Reads F S b := by
  rwa [← funext h]

theorem Reads.same (hS : Reads F S a) (h : ∀ x y, S x y = T x y) : Reads F T a := by
  rwa [← funext fun x => funext (h x)]

theorem Reads.cancel (h : Reads F (fun x y => 2 * S x y) (fun u => 2 * a u)) :
    Reads F S a := by
  intro x u
  have he := h x u
  simp only [Int.cast_mul,Int.cast_ofNat,mul_assoc,← mul_sum] at he
  linarith

def Frame.extend (F : Frame X) (n : ℕ) : Frame (Word n × X) where
  basis := F.basis.walsh n
  origin := (Word.zero n,F.origin)
  fixed x y := by simp [Flat.walsh,at_zero,F.fixed x.2 y.2]

variable {n : ℕ}

def shift (S : Word n → Table X) : Table (Word n × X) :=
  fun x y => S (Word.add x.1 y.1) x.2 y.2

theorem Reads.shifted (S : Word n → Table X) (a : Word n → X → ℤ)
    (h : ∀ z, Reads F (S z) (a z)) :
    Reads (F.extend n) (shift S) (fun u => fourier (fun z => a z u.2) u.1) := by
  have hh := Spin.translate_action F.basis
    (fun z x y => (S z x y:ℝ)) (fun z u => (a z u:ℝ)) h
  intro x u
  simpa only [shift,Frame.extend,fourier,Int.cast_sum,Int.cast_mul] using hh x u

omit [Fintype X] [DecidableEq X] in
theorem Sym.shifted {S : Word n → Table X} (h : ∀ z, Sym (S z)) :
    Sym (shift S) := by
  intro x y
  simp only [shift,Word.comm x.1 y.1,h _ x.2 y.2]

end A57.TwoLayer
end
