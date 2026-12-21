import A57.Peak.Basis

/-!
# The rational projection for one algebraic factor
-/
set_option autoImplicit false
noncomputable section
namespace A57.Peak
open Finset Matrix
open scoped Classical

open A57.Order A57.Order.RootCode
variable {V : Type*} [Fintype V] [DecidableEq V] {C : RootCode V} {z : V → ℝ}
  (h : C.Keep z)

open SpectralMixing SpectralMixing.Layers

omit [DecidableEq V] in
theorem point_mul (u i : V) : C.frame u i = C.p i * C.point u i := rfl

def proj (C : RootCode V) (i : V) := C.read (C.idempotent (C.block i))
def rest (C : RootCode V) (i : V) := univ.filter fun j => C.block j ≠ C.block i

include h in
theorem projected (i u v : V) : rat (proj C i u v) :=
  (idempotent_mem h (C.block i) : C.Defined _) u v

theorem entry (i u v : V) : proj C i u v =
    ∑ j, C.frame u j * C.idempotent (C.block i) j * C.frame v j := by
  rw [proj,C.read_eq,Layers.entry]

theorem fix_col (i j u : V) :
    ∑ v, proj C i u v * C.point v j = C.idempotent (C.block i) j * C.point u j := by
  have he : proj C i * C.frame = C.frame * diagonal (C.idempotent (C.block i)) := by
    rw [proj,C.read_eq]
    change (C.frame * diagonal (C.idempotent (C.block i)) * C.frameᵀ) * C.frame = _
    rw [Matrix.mul_assoc,C.orthogonal,mul_one]
  have ht := congrArg (fun M : Matrix V V ℝ => M u j) he
  simp only [mul_diagonal,point_mul] at ht
  simp only [Matrix.mul_apply,point_mul] at ht
  apply mul_left_cancel₀ (C.nz j)
  rw [Finset.mul_sum]
  calc
    _ = ∑ v, proj C i u v * (C.p j * C.point v j) :=
      sum_congr rfl fun v _ => mul_left_comm _ _ _
    _ = _ := by rw [ht]; ring

theorem signed_block {i j : V} (he : C.block i = C.block j) (u : V) :
    C.point u j = sign h i u * C.point (pick h (index h u)) j := by
  let x := qpoint h u - (sign h i u : C.K) * qpoint h (pick h (index h u))
  have hx (k : V) :
      x.val k = C.point u k - (sign h i u : ℝ) * C.point (pick h (index h u)) k := by
    rw [show x.val k = (C.eval k) x from rfl]
    simp only [x,map_sub,map_mul,map_intCast]
    rfl
  have hz : x.val i = 0 := by rw [hx,sub_eq_zero]; exact signed h i u
  have hj := ((C.blocks_iff _ _).mp he x).mp hz
  rwa [hx,sub_eq_zero] at hj

theorem right (i u v : V) :
    proj C i u v = sign h i v * proj C i u (pick h (index h v)) := by
  rw [entry,entry,Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases he : C.block i = C.block j
  · rw [point_mul v,signed_block h he,point_mul (pick h (index h v))]
    ring
  · simp [idempotent,Ne.symm he]

theorem symm (i u v : V) : proj C i u v = proj C i v u := by
  rw [entry,entry]
  exact sum_congr rfl fun _ _ => by ring

end A57.Peak
end
