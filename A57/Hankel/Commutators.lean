import A57.Hankel.Projection

/-!
# The quotient for the shifted quadratic form

Project away the range of Y ↦ TY − YTᵀ. On an eigenbasis of the
shift this removes just the entries at unequal energies, even when
the input coordinates are not orthonormal.
-/
set_option autoImplicit false
namespace A57.Hankel
open Matrix Finset SpectralMixing.Layers.Exact
variable {V : Type*} [Fintype V]

variable [LinearOrder V]

def directions (T : Mat V) : List (Mat V) :=
  let l := (univ : Finset V).sort
  tabulate (fun p => delta T (Matrix.single p.1 p.2 1)) (l ×ˢ l)

def point (T : Mat V) (x : V → ℚ) : Mat V :=
  remove (directions T) (vecMulVec x x)

noncomputable section
open Submodule

omit [LinearOrder V] in
theorem lift_delta (T Y : Mat V) : liftMatrix (delta T Y) = delta (liftMatrix T) (liftMatrix Y) := by
  change liftMatrix (T * Y - Y * Tᵀ) = _
  rw [lift_sub,lift_mul,lift_mul]
  rfl

theorem directions_span (T : Mat V) :
    span ℝ (lifted (directions T)) = LinearMap.range (delta (liftMatrix T)) := by
  let d := delta (liftMatrix T)
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    change x ∈ directions T at hx
    rw [directions,tabulate_eq] at hx
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
    simp only [lift_delta]
    exact LinearMap.mem_range.mpr ⟨_,rfl⟩
  · rintro _ ⟨Y,rfl⟩
    change d Y ∈ _
    rw [matrix_eq_sum_single Y,map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_sum]
    apply Submodule.sum_mem
    intro j _
    have h : d (Matrix.single i j 1) ∈ span ℝ (lifted (directions T)) := by
      rw [directions,tabulate_eq]
      apply subset_span
      refine ⟨delta T (Matrix.single i j 1),List.mem_map.mpr ⟨(i,j),?_,rfl⟩,?_⟩
      · simp [mem_sort]
      · rw [lift_delta,show liftMatrix (Matrix.single i j 1) = Matrix.single i j 1 from by
          rw [liftMatrix,Matrix.map_single,map_one]]
    simpa only [← map_smul,Matrix.smul_single,smul_eq_mul,mul_one] using
      (span ℝ (lifted (directions T))).smul_mem (Y i j) h

def liftVec (x : V → ℚ) : V → ℝ := fun i => (x i : ℝ)

omit [Fintype V] [LinearOrder V] in
theorem lift_outer (x : V → ℚ) :
    liftMatrix (vecMulVec x x) = vecMulVec (liftVec x) (liftVec x) := by
  ext i j
  simp [liftVec,liftMatrix,vecMulVec]

theorem point_map (T : Mat V) :
    ∃ P : RealMat V →ₗ[ℝ] RealMat V,
      (∀ x, liftMatrix (point T x) = P (vecMulVec (liftVec x) (liftVec x))) ∧
      ∀ Z, P Z = 0 ↔ ∃ Y, liftMatrix T * Y - Y * (liftMatrix T)ᵀ = Z := by
  obtain ⟨P,hp,hk⟩ := kernel (directions T)
  refine ⟨P,fun x => ?_,fun Z => ?_⟩
  · rw [point,hp,lift_outer]
  · rw [hk,directions_span,LinearMap.mem_range]; rfl

end
end A57.Hankel
