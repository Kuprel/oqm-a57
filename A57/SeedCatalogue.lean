import A57.SeedInverse

/-!
# The scalar construction gives exactly the same diagrams

A single tuple of scalar data recovers a full pool, including all signs.
The subgroup, the chosen orientation and the labels determine the rows.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Order
open Matrix Finset SpectralMixing
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
namespace RootCode
variable {C : RootCode V} {z : V → ℝ} (h : C.Keep z) {d : ℕ} (g : Fin d ≃ C.Blocks)

theorem basic_square (u : V) :
    radicalEquiv h g (qpoint h u) ^ 2 = (record h g).basic u ^ 2 := by
  funext b
  apply Subtype.ext
  change C.point u (g b).out ^ 2 =
    Real.sqrt (radicand (C.ratio (g b).out) (levels h u)) ^ 2
  rw [← square_eq h,Real.sqrt_sq_eq_abs,sq_abs]

theorem root_squares (u i : V) :
    C.point u i ^ 2 = (places h g i ((record h g).basic u)) ^ 2 := by
  rw [← map_pow,← basic_square h g u,map_pow,places_apply]
  rfl

theorem all_roots :
    C.pool.X = (record h g).roots (places h g) := by
  ext x
  rw [C.in_pool,← mem_K h,Seed.mem_roots]
  constructor
  · rintro ⟨hx,u,hu⟩
    let y : C.K := ⟨x,hx⟩
    have eq : y ^ 2 = qpoint h u ^ 2 := Subtype.ext (funext hu)
    have ee : radicalEquiv h g y ^ 2 = (record h g).basic u ^ 2 := by
      rw [← map_pow,eq,map_pow,basic_square h g]
    obtain ⟨s,hs⟩ := ((record h g).signs u _).mp ee
    refine ⟨u,s,fun i => ?_⟩
    rw [hs,places_apply]
  · rintro ⟨u,s,hs⟩
    obtain ⟨y,hy⟩ := (radicalEquiv h g).surjective ((record h g).signed u s)
    have e : y.val = x := by
      ext i
      rw [← hs,← hy,places_apply]
    refine ⟨e ▸ y.property,u,fun i => ?_⟩
    rw [← hs i,← map_pow,Seed.squared,map_pow,root_squares h g u i]

theorem scale_eq (i : V) :
    ((record h g).mass (places h g) i)⁻¹ = (C.p i)^2 := by
  have hi := congrFun C.weight_identity i
  have eq : (C.p i)^2 * (record h g).mass (places h g) i = 1 := by
    simpa only [Seed.mass,← root_squares h g,sq,Pi.mul_apply,Pi.one_apply,Finset.sum_apply] using hi
  exact (eq_inv_of_mul_eq_one_left eq).symm

theorem all_scales : ∃ s : V → Bool, C.p = (record h g).scale (places h g) s := by
  refine ⟨fun i => decide (C.p i < 0),funext fun i => ?_⟩
  rw [Seed.scale,scale_eq,Real.sqrt_sq_eq_abs]
  by_cases hi : C.p i < 0
  · simp [hi,abs_of_neg hi]
  · simp [hi,abs_of_nonneg (not_lt.mp hi)]

end RootCode

namespace Diagram

theorem from_levels (E : Diagram V) {z : V → ℝ} (h : E.code.Keep z) :
    ∃ S : Seed V, S.Makes E := by
  let _ : Fintype E.code.Blocks := Fintype.ofFinite _
  let g := (Fintype.equivFin E.code.Blocks).symm
  obtain ⟨s,hs⟩ := RootCode.all_scales h g
  obtain ⟨hf,hd⟩ := RootCode.degree_seed h g
  refine ⟨RootCode.record h g,hf,hd,RootCode.left_level h,RootCode.right_level h,
    RootCode.places h g,s,hs,?_,RootCode.root_squares h g⟩
  exact (congrArg Pool.X E.pool_eq).symm.trans (RootCode.all_roots h g)

end Diagram

/-- The only numerical parameters needed before the finite group
construction are n rational levels and at most n field ratios. -/
def fromScalars (V : Type*) [Fintype V] [DecidableEq V] : Set (Diagram V) :=
  {E | (∃ S : Seed V, S.Makes E) ∧ E.code.obstruction.Nonempty}

theorem scalar_diagrams (V : Type*) [Fintype V] [DecidableEq V] :
    fromScalars V = (↑(bases V) : Set (Diagram V)) := by
  ext E
  rw [fromScalars,Set.mem_ofPred_eq,mem_coe,bases_eq,E.included,E.code.obstruction_iff]
  refine ⟨And.right,fun h => ?_⟩
  obtain ⟨z,hz⟩ := E.code.pass_iff.mp h
  exact ⟨E.from_levels hz,h⟩

theorem scalar_frames (Q : Matrix V V ℝ) :
    (∃ E ∈ fromScalars V, E.code.frame = Q) ↔
      ∃ (G : SimpleGraph V) (D : Modes (G.adjMatrix ℝ)),
        G.Connected ∧ (timeAverage G).rank = 2 ∧ D.Split ∧ D.Q = Q := by
  rw [scalar_diagrams]
  exact basis_criterion Q

end A57.Order
end
