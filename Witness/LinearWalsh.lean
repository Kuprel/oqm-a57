import Witness.Stencils

/-!
# Linearity for integer-valued Walsh sums
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset JointLift
namespace Many
variable {r u g m n b t : ℕ}

namespace W

theorem mul (a : ℤ) (f : Word n → ℤ) (u : Word n) :
    fourier (fun x => a*f x) u = a*fourier f u := by
  rw [fourier,fourier,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem sub (f g : Word n → ℤ) (u : Word n) :
    fourier (fun x => f x - g x) u = fourier f u - fourier g u := by
  simp [fourier,mul_sub,sum_sub_distrib]

theorem add (f g : Word n → ℤ) (u : Word n) :
    fourier (fun x => f x + g x) u = fourier f u + fourier g u := by
  simp [fourier,mul_add,sum_add_distrib]

theorem test (P : Prop) [Decidable P] (f : Word n → ℤ) (u : Word n) :
    fourier (fun x => if P then f x else 0) u = if P then fourier f u else 0 := by
  by_cases h : P <;> simp [h]

theorem sum {I : Type} [Fintype I] (f : Word n → I → ℤ) (u : Word n) :
    fourier (fun x => ∑ i, f x i) u = ∑ i, fourier (fun x => f x i) u := by
  simp only [fourier,mul_sum]
  rw [sum_comm]

end W

end Many
end A57.Witness
end
