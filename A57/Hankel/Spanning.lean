import A57.Hankel.Validation

/-!
# At least one nonsingular pivot in each nonempty fibre

The real spanning property of the first n walk columns at both marks
implies the existence of a nonsingular rational minor. It is visible
in the original word, before the choice of a graph.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Hankel
open Matrix Finset A57.Boundary A57.Boundary.Views SpectralMixing.Layers.Exact
open scoped Classical
variable {V : Type*} [Fintype V] [LinearOrder V]

theorem minor {M : Mat V} {q : Bool → V} (hs : Mᵀ = M)
    (h : Spans (walks (liftMatrix M) q)) : ∃ p : Pivots V, (columns M q p).det ≠ 0 := by
  let A : Matrix (Probe V) V ℝ := Matrix.of fun i v => walks (liftMatrix M) q v (now i)
  have hc : LinearIndependent ℝ A.col := by
    refine Fintype.linearIndependent_iff.mpr fun c hz => ?_
    have he : c = 0 := by
      apply h.test
      intro i
      have hi := congrFun hz i
      simpa [Matrix.col,A,Finset.sum_apply,mul_comm] using hi
    exact fun i => congrFun he i
  obtain ⟨p,hp⟩ := A57.Compute.select_rows A hc
  refine ⟨p,?_⟩
  rw [det_cast,← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_cols_iff_isUnit]
  have eq : (liftMatrix (columns M q p)).col = A.row ∘ p := by
    funext i j
    change ((M ^ (p i).2.val) j (q (p i).1) : ℝ) =
      (liftMatrix M ^ (p i).2.val) (q (p i).1) j
    rw [← A57.Compute.lift_pow,power_symm hs]
    rfl
  rwa [eq]

theorem pivot {w : Word V} {D : Data V} (hw : D.record = decode w)
    (E : Extension D) (e : V ≃ ↥E.shell) : ∃ p : Pivots V, (form w p false).det ≠ 0 := by
  have he : E.matrix e = liftMatrix ((E.graph e).adjMatrix ℚ) := by
    rw [A57.lift_adjacency,E.adjacency]
  have hs := E.controls e
  have hr := E.records e
  rw [he] at hs
  rw [he,hw] at hr
  obtain ⟨p,hp⟩ := minor (adj_symm _) hs
  exact ⟨p,(nonsingular p (adj_symm _) hr).mpr hp⟩

theorem exists_pivot (w : Word V) (h : 0 < Boundary.multiplicity w) :
    ∃ p : Pivots V, (form w p false).det ≠ 0 := by
  unfold Boundary.multiplicity at h
  split at h
  next he =>
    rw [Data.count] at h
    obtain ⟨H,hH⟩ := card_pos.mp h
    let E := he.choose.extension ⟨H,hH⟩
    obtain ⟨e⟩ := E.full_iff.mp (he.choose.full ⟨H,hH⟩)
    exact pivot he.choose_spec E e
  next => exact (Nat.lt_irrefl 0 h).elim

end A57.Hankel
end
