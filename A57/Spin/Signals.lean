import A57.Spin.Input

/-!
# Symmetric sign matrices with the prescribed responses
-/
set_option autoImplicit false
noncomputable section
namespace A57.Spin
open Finset Matrix
open scoped Classical

open A57.Witness A57.Witness.Word A57.Witness.Double A57.Witness.Many
variable {t g l : ℕ}

namespace ArrayData
variable (A : ArrayData t g)

variable (B : A.Table)

def baseMatrix (z : Space g) (x y : A.G.Label) : ℝ :=
  (A.background B z:ℝ) - if z = zero _ ∧ x = y then 2 else 0

def baseResponse (z : Space g) (u : A.G.Label) : ℤ :=
  A.background B z * A.massAt u - if z = zero _ then 2 else 0

def matrixAt (i : Control t) : Word (40*g+1) → A.G.Label → A.G.Label → ℝ
  | bit false z => fun x y => A.baseMatrix B z x y - 2*A.delta B i z x y
  | bit true z => fun x y => -A.baseMatrix B z x y

def amplitude (i : Control t) : Word (40*g+1) → A.G.Label → ℤ
  | bit false z => fun u => A.baseResponse B z u - 2*A.pulse B i z u
  | bit true z => fun u => -A.baseResponse B z u

def signal (i : Control t) (x y : A.Labels) : ℝ :=
  A.matrixAt B i (add x.1 y.1) x.2 y.2

theorem reverse (i : Control t) (x y : A.Labels) : A.signal B i x y = A.signal B i y x := by
  rw [signal,signal,Word.comm]
  cases add y.1 x.1 with
  | bit b z =>
    cases b <;> simp only [matrixAt,baseMatrix,eq_comm,A.delta_symm B i z x.2 y.2]

theorem signs (i : Control t) (x y : A.Labels) :
    A.signal B i x y = 1 ∨ A.signal B i x y = -1 := by
  unfold signal
  cases add x.1 y.1 with
  | bit b z =>
    by_cases hz : z = zero _
    · subst z
      by_cases he : x.2 = y.2 <;> cases b <;>
        norm_num [matrixAt,baseMatrix,he,A.background_zero,A.delta_zero]
    rcases A.delta_choice B i z x.2 y.2 with he|he <;> cases b <;>
      rcases unit_cases (A.background_sign B z) with hs|hs <;>
        norm_num [matrixAt,baseMatrix,hz,he,hs]

theorem base_sum (q : Space g) (u : A.G.Label) :
    fourier (fun z => A.baseResponse B z u) q =
      fourier (A.background B) q * A.massAt u - 2 := by
  have hc : char q (zero _) = 1 := by rw [Word.symmetric,Word.at_zero]
  simp [fourier,baseResponse,mul_sub,← mul_assoc,sum_sub_distrib,mul_ite,hc,sum_mul]

theorem amplitude_sum (i : Control t) (u : A.Labels) :
    fourier (fun w => A.amplitude B i w u.2) u.1 = A.value B i u := by
  rcases u with ⟨w,x⟩
  cases w with
  | bit c q =>
    change fourier (fun w => A.amplitude B i w x) (bit c q) =
      A.readout B (A.background B) c q x i
    rw [Word.split]
    have h1 : fourier (fun z => A.amplitude B i (bit false z) x) q =
        fourier (fun z => A.baseResponse B z x) q -
        2*fourier (fun z => A.pulse B i z x) q := by
      simp only [amplitude,fourier,mul_sub,sum_sub_distrib,mul_left_comm (char q _) 2,← mul_sum]
    have h2 : fourier (fun z => A.amplitude B i (bit true z) x) q =
        -fourier (fun z => A.baseResponse B z x) q := by simp [amplitude,fourier]
    rw [h1,h2,A.base_sum,A.read_sum,readout,common]
    cases c <;> simp [sign] <;> ring

variable [NeZero t]

theorem base_action (z : Space g) :
    Acts A.G.matrix.standard (A.baseMatrix B z) (fun x => (A.baseResponse B z x:ℝ)) := by
  intro x u
  simp only [baseMatrix,sub_mul,sum_sub_distrib,← mul_sum,A.G.ones x u,baseResponse,massAt]
  by_cases hz : z = zero _ <;> by_cases hu : u = A.G.unit <;>
    simp [hz,hu,ite_mul] <;> ring

theorem matrix_action (i : Control t) (w : Word (40*g+1)) :
    Acts A.G.matrix.standard (A.matrixAt B i w) (fun x => (A.amplitude B i w x:ℝ)) := by
  intro x u
  cases w with
  | bit b z =>
    cases b
    · simp only [matrixAt,sub_mul,sum_sub_distrib,mul_assoc,← mul_sum,
        A.base_action B z x u,A.delta_action B i z x u,amplitude]
      push_cast
      ring
    · simp only [matrixAt,neg_mul,sum_neg_distrib,A.base_action B z x u,amplitude,
        Int.cast_neg,mul_neg]

theorem action (i : Control t) :
    Acts (A.G.matrix.standard.walsh (40*g+1)) (A.signal B i) (fun u => (A.value B i u:ℝ)) := by
  intro x u
  simp only [← A.amplitude_sum B i u,fourier,Int.cast_sum,Int.cast_mul]
  exact translate_action A.G.matrix.standard (A.matrixAt B i)
    (fun z v => (A.amplitude B i z v:ℝ)) (A.matrix_action B i) x u

end ArrayData

end A57.Spin
end
