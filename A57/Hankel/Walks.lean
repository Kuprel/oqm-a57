import A57.Hankel.Model

/-!
# Reproduction of the word and uniqueness of the change of basis

The model transports each power of each port to its walk vector.
The selected walks have the coordinate unit vectors for preimages,
so X can be read back from the labelled output and its two marks.
-/
set_option autoImplicit false
namespace A57.Hankel
open Matrix Finset A57.Boundary SpectralMixing.Layers.Exact
variable {V : Type*} [Fintype V] [LinearOrder V]

theorem seed_sum (M : Mat V) (q : Bool → V) (u v : Port) :
    product M (seed q u) (seed q v) =
    ∑ i ∈ probeSet q u, ∑ j ∈ probeSet q v, M i j := by
  cases u <;> cases v <;> simp [product,seed,probeSet,mulVec,dotProduct,Pi.single_apply]

theorem lift_sum (M : Mat V) (q : Bool → V) (k : Index V) (u v : Port) :
    (product (M ^ k.val) (seed q u) (seed q v) : ℝ) =
      walkRecord (liftMatrix M) q k u v := by
  rw [seed_sum,walkRecord,← A57.Compute.lift_pow]
  simp [liftMatrix]

omit [LinearOrder V] in
theorem lift_read (w : Word V) (k : Index V) (u v : Port) :
    (read w k u v : ℝ) = decode w k u v := by simp [read,decode]

omit [LinearOrder V] in
theorem lift_action (M : Mat V) (x : Vec V) :
    liftVec (M *ᵥ x) = liftMatrix M *ᵥ liftVec x := by
  funext i
  simp [liftVec,liftMatrix,mulVec,dotProduct]

omit [Fintype V] in
theorem lift_unit (i : V) :
    liftVec (Pi.single i 1) = Pi.single i 1 := by
  funext j
  by_cases h : j = i <;> simp [liftVec,h]

theorem lift_identity : liftMatrix (1 : Mat V) = 1 := by
  simpa only [pow_zero] using A57.Compute.lift_pow (0 : Mat V) 0

namespace Model
variable {S : Space V} {M X F : Mat V} {q : Bool → V}
  {w : Word V} {p : Pivots V} (D : Model S M q X F)
include D

theorem walk (hT : S.B * S.T = S.C) (u : Port) (k : ℕ) :
    X *ᵥ S.step u k = M ^ k *ᵥ seed q u := by
  rw [Space.step_eq,mulVec_mulVec,D.power hT,← mulVec_mulVec,D.start]

theorem fixed (hT : S.B * S.T = S.C) (ha : S.Anchored p) : X = columns M q p := by
  ext i j
  have e := D.walk hT (some (p j).1) (p j).2.val
  rw [ha j,seed,mulVec_single_one,mulVec_single_one] at e
  exact congrFun e i

theorem moments (hT : S.B * S.T = S.C) (k : Index V) (u v : Port) :
    S.moment k u v = product (M ^ k.val) (seed q u) (seed q v) := by
  rw [Space.moment,← D.metric,metric_value,D.start,D.walk hT]
  rfl

theorem record (h : S.Valid w p) : walkRecord (liftMatrix M) q = decode w := by
  funext k u v
  rw [← lift_sum,← D.moments h.shift,h.reproduces,lift_read]

theorem reproduce (hT : S.B * S.T = S.C)
    (h : walkRecord (liftMatrix M) q = decode w) : S.moment = read w := by
  funext k u v
  apply (Rat.cast_inj (α := ℝ)).mp
  rw [D.moments hT,lift_sum,h,lift_read]

end Model
end A57.Hankel
