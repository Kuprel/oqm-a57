import Witness.Corners

/-!
# How each partial label acts in the product basis
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset JointLift
namespace Many
variable {r u g m n b t : ℕ}

variable {K : Type} [Fintype K] [DecidableEq K]

namespace Grid
variable (G : Grid K) {s : Finset K}

omit [Fintype K] in
theorem local_action (c : G.Node s) (i : K) (x z : Fin (G.h i)) :
    (∑ y, G.localEntry c i x y * (G.M i).C y z) =
      if i ∈ s → G.extend c i = z then
        (G.M i).C x z * (if i ∈ s then (G.h i:ℝ) else 1) else 0 := by
  by_cases h : i ∈ s
  · simp only [localEntry,h,↓reduceIte,mul_assoc,← mul_sum,G.inner,true_implies]
    by_cases he : G.extend c i = z <;> simp [he]
  · simp [localEntry,h,ite_mul]

theorem node_action (c : G.Node s) (x z : G.Label) :
    (∑ y, G.atom c x y * G.basis y z) =
      G.basis x z * G.volume s * (if c = G.cut s z then (1:ℝ) else 0) := by
  have eq : (∀ i, i ∈ s → G.extend c i = z i) ↔ c = G.cut s z := by
    constructor
    · intro h
      funext i
      exact (G.extend_at c i.property).symm.trans (h i i.property)
    · rintro rfl i hi
      rw [G.extend_at _ hi]
      rfl
  have hprod : (∏ i, if i ∈ s then (G.h i:ℝ) else 1) = G.volume s := by
    rw [← prod_filter]
    simp [volume]
  simp only [basis,atom,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i y => G.localEntry c i (x i) y * (G.M i).C y (z i))]
  simp only [G.local_action,Fintype.prod_ite_zero,prod_mul_distrib,eq,hprod]
  split <;> simp

variable [Nonempty K]

theorem action (c : G.Node s) (x z : G.Label) :
    (∑ y, G.atom c x y * G.matrix.standard.U y z) =
      G.matrix.standard.U x z * G.volume s * (if c = G.cut s z then (1:ℝ) else 0) := by
  have hu (y : G.Label) : G.matrix.standard.U y z = G.matrix.scale * G.basis y z := rfl
  simp only [hu,mul_left_comm _ G.matrix.scale,← mul_sum,G.node_action]
  ring

theorem ones (x z : G.Label) :
    (∑ y, G.matrix.standard.U y z) = G.matrix.standard.U x z *
      (if z = G.unit then (G.volume univ:ℝ) else 0) := by
  have he := G.matrix.inner G.unit z
  have ht (x) : G.matrix.C x G.unit = 1 := G.matrix.ones x
  have hv : G.volume univ = 2*G.matrix.q := G.cardinal.symm.trans G.matrix.size
  simp only [ht,one_mul] at he
  simp only [Hadamard.standard,Matrix.of_apply,← mul_sum,he,hv]
  by_cases h : z = G.unit
  · subst z
    simp [ht]
  · simp [h,Ne.symm h]

end Grid

end Many
end A57.Witness
end
