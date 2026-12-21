import Witness.Hadamard

/-! # Diagonalizing a matrix of translated blocks -/
set_option autoImplicit false
noncomputable section
namespace A57.Spin
open Finset Matrix A57.Witness A57.Witness.Word
variable {n : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z]

def Acts (F : Flat Z) (A : Z → Z → ℝ) (r : Z → ℝ) :=
  ∀ x u, (∑ y, A x y * F.U y u) = F.U x u * r u

def WalshActs (F : Flat Z) (A : Word n → Z → Z → ℝ) (r : Word n → Z → ℝ) :=
  ∀ x u : Word n × Z, (∑ y : Word n × Z, A (add x.1 y.1) x.2 y.2 * (F.walsh n).U y u) =
    (F.walsh n).U x u * r u.1 u.2

theorem translate_action (F : Flat Z) (A : Word n → Z → Z → ℝ)
    (r : Word n → Z → ℝ) (hr : ∀ z, Acts F (A z) (r z)) :
    WalshActs F A (fun v u => ∑ z, (char v z:ℝ) * r z u) := by
  rintro ⟨x,a⟩ ⟨v,u⟩
  rw [Fintype.sum_prod_type]
  simp only [Flat.walsh,of_apply]
  rw [← Equiv.sum_comp (translate x)
    (fun y => ∑ b, A (add x y) a b * (Transform.scale n * (char v y:ℝ) * F.U b u)),mul_sum]
  refine sum_congr rfl fun z _ => ?_
  change (∑ b, A (add x (add x z)) a b *
    (Transform.scale n * (char v (add x z):ℝ) * F.U b u)) = _
  rw [Word.cancel,Word.multiplicative,Int.cast_mul]
  simp only [mul_left_comm (A z a _) (Transform.scale _ * _),← mul_sum,hr z a u]
  ring

end A57.Spin
end
