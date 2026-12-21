import Witness.Stencils

/-!
# Integer scaling of the partial corrections
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset JointLift
namespace Many
variable {r u g m n b t : ℕ}

variable {K : Type} [Fintype K] [DecidableEq K]

namespace Route
variable {G : Grid K} (R : Route G r b)

variable [Nonempty K]

def fee (d : G.Label) (X : ∀ j, R.Level j → ℤ) (i : G.Label) : ℤ :=
  ∑ j, ((R.size j:ℤ)/4)*R.adjust d X j (R.view j i)

def tax (d : G.Label) (s : ℤ) (X : ∀ j, R.Level j → ℤ) (i : G.Label) : ℤ :=
  R.fee d X i + ((G.volume univ:ℤ)/4) * (if d = i then s else 0)

theorem four_tax (d : G.Label) (s : ℤ) (X : ∀ j, R.Level j → ℤ) (i : G.Label) :
    4 * R.tax d s X i = R.totalValue (R.adjust d X) (fun y => if d = y then s else 0) i := by
  unfold tax totalValue fee
  rw [mul_add,mul_sum,← mul_assoc 4 ((G.volume univ:ℤ)/4),
      show 4*((G.volume univ:ℤ)/4) = G.volume univ by have := G.divides univ_nonempty; omega]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [← mul_assoc,show 4*((R.size j:ℤ)/4) = R.size j by have := R.multiple j; omega]

theorem tax_dvd (d : G.Label) (s : ℤ) (X : ∀ j, R.Level j → ℤ) (i : G.Label)
    (hr : R.root.Nonempty) : ((G.volume R.root:ℤ)/4) ∣ R.tax d s X i := by
  have hm : 4*((G.volume R.root:ℤ)/4) = G.volume R.root := by
    have := G.divides hr
    omega
  rw [← mul_dvd_mul_iff_left (by decide : (4:ℤ) ≠ 0),hm,R.four_tax,totalValue]
  apply dvd_add
  · apply dvd_sum
    intro j _
    apply dvd_mul_of_dvd_left
    exact_mod_cast R.initial j
  · apply dvd_mul_of_dvd_left
    exact_mod_cast (prod_dvd_prod_of_subset _ _ G.h (subset_univ R.root))

omit [Nonempty K] in
theorem tax_zero {d : G.Label} (hd : G.cut R.root d ≠ G.cut R.root G.unit)
    (s : ℤ) (X : ∀ j, R.Level j → ℤ) (h : ∀ j, X j (R.view j G.unit) = 0) :
    R.tax d s X G.unit = 0 := by
  have hn : d ≠ G.unit := fun e => hd (by rw [e])
  have ht (j) : R.view j d ≠ R.view j G.unit := by
    intro he
    apply hd
    funext k
    exact congrFun he ⟨k.val,R.root_sub j k.property⟩
  simp [tax,fee,adjust,ht,h,hn]

omit [Nonempty K] [Fintype K] in
theorem geometry (j : Fin r) (d i : G.Label) (X : R.Level j → ℤ) :
    (∑ c, (X c:ℝ) * ((if c = R.view j i then (1:ℝ) else 0) -
      if R.view j d = R.view j i then 1 else 0)) =
      (X (R.view j i):ℝ) - if R.view j d = R.view j i then ↑(∑ c, X c) else 0 := by
  simp only [mul_sub,sum_sub_distrib,mul_ite,mul_one,mul_zero,sum_ite_eq',
    mem_univ,↓reduceIte,Int.cast_sum]
  split <;> simp

end Route

end Many
end A57.Witness
end
