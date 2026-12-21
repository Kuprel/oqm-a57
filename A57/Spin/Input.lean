import A57.Spin.Switch

/-!
# Evaluating the channel sums for the Walsh bits and tensor labels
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

variable (B : A.Table) (i : Control t) (q : Space g) (x : A.G.Label)

def wbit (p : Chunk) : ℤ := if some (Sum.inl p) = i then 1 else 0
def tbit (j : Port t) : ℤ := if some (Sum.inr j) = i then 1 else 0

theorem chunk_sum (p : Chunk) :
    (∑ k : Bool ⊕ Fin g, fourier (B.raw (.inl (p,k))) q * A.coeff i (.inl (p,k)) x) =
      Probe.test (A.probes B) q p + Probe.record (A.probes B) q p * wbit i p := by
  rw [Fintype.sum_sum_type,Fintype.sum_bool,add_comm (fourier _ _ * _) (fourier _ _ * _)]
  simp only [coeff,gain,gate,source,eq_self,true_or,reduceCtorEq,false_or,
    ↓reduceIte,mul_one,← sum_mul]
  rfl

theorem gain_sum (j : Port t) (f : Local A.G j → ℤ) :
    (∑ k, f k * A.weight j k x) = A.factor j * (A.page j).tap (x j.1) f := by
  rw [← Strip.tap_sum,mul_sum]
  exact sum_congr rfl fun k _ => by rw [weight,mul_left_comm]

theorem port_sum (j : Port t) :
    (∑ u : Local A.G j × Position g,
       fourier (B.raw (.inr ⟨j,u⟩)) q * A.coeff i (.inr ⟨j,u⟩) x) =
      A.baseAt (A.assignment B) q x j + A.digitAt (A.assignment B) q x j * tbit i j := by
  rw [Fintype.sum_prod_type]
  simp only [Position,Fintype.sum_option,coeff,gain,gate,source,eq_self,true_or,reduceCtorEq,
    false_or,↓reduceIte,one_mul,← sum_mul,sum_add_distrib]
  change (∑ k, (A.page j).low (A.assignment B j) q k * A.weight j k x) +
    (∑ k, (A.page j).high (A.assignment B j) q k * (tbit i j * A.weight j k x)) = _
  simp only [mul_comm (tbit i j),← mul_assoc,← sum_mul,A.gain_sum]
  rfl

theorem extra_sum :
    (∑ p, Probe.record (A.probes B) q p * wbit i p) +
    (∑ j, A.digitAt (A.assignment B) q x j * tbit i j) = A.correction B q x i := by
  rcases i with _|(_|_) <;> simp [wbit,tbit,correction,mul_ite]

theorem read_sum :
    fourier (fun z => A.pulse B i z x) q = A.sumAt B q x + A.correction B q x i := by
  rw [A.pulse_transform,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_sigma]
  simp only [A.chunk_sum,A.port_sum,sum_add_distrib]
  rw [add_add_add_comm,A.extra_sum]
  rfl

end ArrayData

end A57.Spin
end
