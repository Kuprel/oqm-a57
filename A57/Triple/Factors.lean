import A57.Triple.Data

/-!
# Each rational factor gives one column or a pair
-/
set_option autoImplicit false
noncomputable section
namespace A57.Triple
open Finset Matrix
open scoped Classical

open SpectralMixing A57.Order A57.Order.RootCode A57.Peak
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace Frame
variable (D : Frame G) {i j k : V}

def orbit (i : V) := univ.filter fun j => D.code.block i = D.code.block j

theorem mem : j ∈ D.orbit i ↔ D.code.block i = D.code.block j := by
  simp [orbit]

@[simp] theorem refl (i : V) : i ∈ D.orbit i := D.mem.mpr rfl

theorem same_orbit (hj : j ∈ D.orbit i) : D.orbit j = D.orbit i := by
  ext k
  rw [D.mem,D.mem,← D.mem.mp hj]

open Polynomial in
theorem root_of_mem (hj : j ∈ D.orbit i) :
    D.z j ∈ ((minpoly ℚ (D.z i)).map (algebraMap ℚ ℝ)).roots := by
  let p := minpoly ℚ (D.z i)
  have he (k : V) : aeval (D.z k) p = (aeval (energy D.h) p).val k :=
    aeval_algHom_apply (D.code.eval k) (energy D.h) p
  have hi := (eigenvalue_degree D.conn D.rank (D.eigen i)).1
  rw [Polynomial.mem_roots (((minpoly.monic hi).map _).ne_zero),IsRoot.def,eval_map,
    ← aeval_def]
  change aeval (D.z j) p = 0
  rw [he,← (D.code.blocks_iff i j).mp (D.mem.mp hj),← he]
  exact minpoly.aeval _ _

theorem short (i : V) : (D.orbit i).card ≤ 2 := by
  let p := (minpoly ℚ (D.z i)).map (algebraMap ℚ ℝ)
  have hs : (D.orbit i).image D.z ⊆ p.roots.toFinset := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact Multiset.mem_toFinset.mpr (D.root_of_mem hj)
  rw [← card_image_of_injective _ D.simple]
  refine (card_le_card hs).trans (p.roots.toFinset_card_le.trans
    ((Polynomial.card_roots' p).trans ?_))
  unfold p
  rw [Polynomial.natDegree_map]
  exact D.bound i

theorem transfer (hj : j ∈ D.orbit i) {a : ℤ} (he : D.z i = a) : j = i := by
  let x := energy D.h - (a : D.code.K)
  have hx (k : V) : x.val k = D.z k - a := by
    change D.code.eval k (energy D.h - a) = _
    rw [map_sub,map_intCast]
    rfl
  have hz := ((D.code.blocks_iff i j).mp (D.mem.mp hj) x).mp (by rw [hx,he,sub_self])
  rw [hx,sub_eq_zero] at hz
  exact D.simple (hz.trans he.symm)

theorem rational_sum (i : V) (k : ℕ) : rat (∑ j ∈ D.orbit i, D.z j ^ k) := by
  let w := D.z ^ k * D.code.idempotent (D.code.block i)
  have hw : D.code.Defined w := D.code.K.mul_mem
    (D.code.K.pow_mem (kept_in_K D.h) k) (idempotent_mem D.h _)
  have he : ∑ j ∈ D.orbit i, D.z j ^ k = ∑ j, w j := by
    rw [orbit,sum_filter]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : D.code.block i = D.code.block j
    · simp [w,idempotent,hj]
    · simp [w,idempotent,hj,Ne.symm hj]
  rw [he,← Boundary.trace_form D.code.orthogonal,← D.code.read_eq]
  exact rat.sum (fun u => hw u u)

end Frame

end A57.Triple
end
