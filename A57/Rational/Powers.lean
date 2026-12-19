import A57.Rational.Lift

/-!
# Detecting a simple spectrum by the dimension of the powers

We work over the reals in the correctness argument only. No algebraic
root isolation is needed to obtain the multiplier space.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Compute
open A57.Search SpectralMixing SpectralMixing.Layers SpectralMixing.Layers.Exact
open Matrix Finset Module Submodule

variable {V : Type*} [Fintype V] [DecidableEq V] {A Q : Matrix V V ℝ}

def powers (A : Matrix V V ℝ) (i : Index V) := A ^ i.val
def generated (A : Matrix V V ℝ) := span ℝ (Set.range (powers A))

theorem lift_pow (Z : Matrix V V ℚ) (j : ℕ) :
    liftMatrix (Z^j) = (liftMatrix Z)^j := by
  induction j with
  | zero =>
    rw [pow_zero,pow_zero]
    ext u v
    simp [liftMatrix, Matrix.one_apply]; split <;> simp
  | succ j ih => rw [pow_succ,pow_succ,lift_mul,ih]

theorem combine_fin (A : Matrix V V ℝ) (c : ℕ → ℝ) :
    combine A c = ∑ i : Index V, c i.val • powers A i :=
  (Fin.sum_univ_eq_sum_range (fun i => c i • A^i) _).symm

theorem mem_generated (X : Matrix V V ℝ) :
    X ∈ generated A ↔ ∃ c, combine A c = X := by
  rw [generated,mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨d,rfl⟩
    exact ⟨fun j => if h : j < Fintype.card V then d ⟨j,h⟩ else 0,
      by simp [combine_fin]⟩
  · rintro ⟨d,rfl⟩
    exact ⟨fun i => d i.val, (combine_fin A d).symm⟩

theorem generated_le (D : Modes A) : generated A ≤ space D.Q := by
  intro X hx
  obtain ⟨c,rfl⟩ := (mem_generated _).mp hx
  rw [combine_eq D]
  exact ⟨_,rfl⟩

theorem eq_of_simple [Nonempty V] (D : Modes A) (hi : Function.Injective D.energy) :
    generated A = space D.Q := by
  apply le_antisymm (generated_le D)
  rintro _ ⟨z,rfl⟩
  obtain ⟨c,h⟩ := D.realize (Function.extend D.energy z 0)
  apply (mem_generated _).mpr
  refine ⟨c,?_⟩
  rw [combine_eq D]
  exact congrArg (form D.Q) (funext fun i => (h i).trans (hi.extend_apply _ _ _))

theorem key_space [Nonempty V] (a : Key A) : generated A = space a.Q :=
  eq_of_simple (⟨a.y,a.Q,a.orth,mul_eq_one_comm.mp a.orth,a.eqn⟩ : Modes A) a.simple

theorem simple_of_eq (D : Modes A) (h : generated A = space D.Q) :
    Function.Injective D.energy := by
  intro i j he
  by_contra hn
  have hm : form D.Q (Pi.single i 1) ∈ generated A := h.symm ▸
    (show form D.Q (Pi.single i 1) ∈ space D.Q from ⟨_,rfl⟩)
  obtain ⟨c,hc⟩ := (mem_generated _).mp hm
  rw [combine_eq D] at hc
  have h' := A57.Order.form_injective D.cols hc
  have e := congrFun h' i
  rw [he,congrFun h' j] at e
  simp [Ne.symm hn] at e

theorem key_iff [Nonempty V] :
    Nonempty (Key A) ↔ A.IsSymm ∧ LinearIndependent ℝ (powers A) := by
  constructor
  · rintro ⟨a⟩
    refine ⟨(full_space a.orth).symmetric A ⟨a.y,a.eqn.symm⟩,?_⟩
    rw [linearIndependent_iff_card_eq_finrank_span]
    change Fintype.card (Index V) = finrank ℝ (generated A)
    rw [key_space a,dimension a.orth,Fintype.card_fin]
  · rintro ⟨hs,hi⟩
    let D := modes (isHermitian_iff_isSymm.mpr hs)
    have hd : finrank ℝ (generated A) = Fintype.card V := by
      unfold generated
      rw [finrank_span_eq_card hi,Fintype.card_fin]
    have he := Submodule.eq_of_le_of_finrank_eq (generated_le D)
      (hd.trans (dimension D.cols).symm)
    exact ⟨D.Q,D.cols,D.energy,simple_of_eq D he,D.decomp⟩

end A57.Compute
end
