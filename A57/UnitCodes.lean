import A57.LatticeList

/-!
# Building the frame from a lattice of units

Choose a positive definite form with diagonal weights p_i^2. All points
lie in one integral additive group. Unit length, distinctness and one
common positive coordinate force orthogonality. The endpoint conditions
involve just squares in the coordinate algebra, with a unit pivot in
each coordinate. No input graph or orthogonality test occurs in RootCode.
-/

set_option autoImplicit false
noncomputable section
namespace A57.Order
open Matrix Finset SpectralMixing SpectralMixing.Layers
open scoped Classical
variable {V : Type*} [Fintype V]

def pairing (p x y : V → ℝ) : ℝ := (p*x) ⬝ᵥ (p*y)

def integralOn (p : V → ℝ) (L : AddSubgroup (V → ℝ)) : Prop :=
  ∀ x ∈ L, ∀ y ∈ L, whole (pairing p x y)

structure RootCode (V : Type*) [Fintype V] where
  p : V → ℝ
  nz : ∀ i, p i ≠ 0
  units : AddSubgroup (V → ℝ)
  integral : integralOn p units
  point : V → V → ℝ
  member : ∀ u, point u ∈ units
  unit : ∀ u, pairing p (point u) (point u) = 1
  distinct : Function.Injective point
  orient : ∃ i, ∀ u, 0 < point u i
  a : V
  b : V
  pivot : ∀ i, point a i = 1 ∨ (point a i = 0 ∧ point b i = 1)
  varies : ∃ i, (point a i)^2 ≠ (point b i)^2
  interpolate : ∀ u, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∀ i,
    (point u i)^2 = (1-t)*(point a i)^2 + t*(point b i)^2

private theorem vector_pos {v : V → ℝ} (h : v ≠ 0) : 0 < v ⬝ᵥ v :=
  lt_of_le_of_ne (sum_nonneg fun i _ => mul_self_nonneg (v i))
    (fun he => h (dotProduct_self_eq_zero.mp he.symm))

theorem unit_dot {x y : V → ℝ}
    (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) (hi : whole (x ⬝ᵥ y))
    (hd : x ≠ y) (hp : x ≠ -y) : x ⬝ᵥ y = 0 := by
  have h₁ := vector_pos (sub_ne_zero.mpr hd)
  have h₂ := vector_pos (show x + y ≠ 0 from fun he => hp (eq_neg_of_add_eq_zero_left he))
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm y x] at h₁
  rw [add_dotProduct,dotProduct_add,dotProduct_add,dotProduct_comm y x] at h₂
  obtain ⟨k,hk⟩ := hi
  have a : k < 1 := by
    have : (k : ℝ) < 1 := by linarith
    exact_mod_cast this
  have b : -1 < k := by
    have : (-1 : ℝ) < k := by linarith
    exact_mod_cast this
  rw [hk,show k = 0 by omega,Int.cast_zero]

/-- Coordinates of a vector in an orthonormal basis, with the weights removed. -/
theorem expand [DecidableEq V] {p : V → ℝ} (hn : ∀ i, p i ≠ 0) {x : V → V → ℝ}
    (hx : ∀ i j, ∑ u, p i*x u i*(p j*x u j) = if i = j then 1 else 0)
    (y : V → ℝ) (i : V) :
    ∑ u, pairing p (x u) y * x u i = y i := by
  classical
  apply mul_left_cancel₀ (hn i)
  simp only [pairing,dotProduct,Pi.mul_apply,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ j, (∑ u, p i*x u i*(p j*x u j)) * (p j*y j) := by
      refine sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
      exact sum_congr rfl fun u _ => by ring
    _ = p i * y i := by simp [hx]

variable [DecidableEq V]

theorem expand_of_matrix {p : V → ℝ} (hn : ∀ i, p i ≠ 0) {x : V → V → ℝ}
    {Q : Matrix V V ℝ} (hq : Qᵀ * Q = 1) (he : ∀ u i, Q u i = p i*x u i)
    (y : V → ℝ) (i : V) :
    ∑ u, pairing p (x u) y * x u i = y i := by
  apply expand hn _ y i
  intro j k
  have hm := congrArg (fun m : Matrix V V ℝ => m j k) hq
  simpa only [Matrix.mul_apply,transpose_apply,he,Matrix.one_apply] using hm

namespace RootCode
variable (C : RootCode V)

def frame : Matrix V V ℝ := Matrix.of fun u i => C.p i * C.point u i

theorem orthogonal : C.frameᵀ * C.frame = 1 := by
  apply mul_eq_one_comm.mp
  ext u v
  rw [Matrix.mul_apply,Matrix.one_apply]
  change pairing C.p (C.point u) (C.point v) = _
  split
  · next h => rw [h,C.unit]
  · next h =>
    apply unit_dot (C.unit u) (C.unit v)
      (C.integral _ (C.member u) _ (C.member v))
    · intro he
      apply h
      apply C.distinct
      funext i
      exact mul_left_cancel₀ (C.nz i) (congrFun he i)
    · intro he
      obtain ⟨i,hi⟩ := C.orient
      have hh : C.point u i = -C.point v i := by
        apply mul_left_cancel₀ (C.nz i)
        rw [mul_neg]
        exact congrFun he i
      linarith [hi u,hi v]

theorem shape : Shape C.frame := by
  constructor
  · obtain ⟨i,hi⟩ := C.orient
    refine ⟨i,fun u v => ?_⟩
    change 0 < C.p i*C.point u i*(C.p i*C.point v i)
    rw [mul_mul_mul_comm]
    exact mul_pos (mul_self_pos.mpr (C.nz i)) (mul_pos (hi u) (hi v))
  · obtain ⟨k,hk⟩ := C.varies
    refine ⟨C.a,C.b,⟨form C.frame (Pi.single k 1),⟨_,rfl⟩,?_⟩,?_⟩
    · rw [atom,atom,← sq,← sq]
      simp only [frame,of_apply,mul_pow]
      exact fun he => hk (mul_left_cancel₀ (pow_ne_zero 2 (C.nz k)) he)
    · intro u
      obtain ⟨t,_,_,ht⟩ := C.interpolate u
      refine ⟨t,?_⟩
      rintro _ ⟨z,rfl⟩
      rw [entry,entry,entry,Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [frame,of_apply]
      linear_combination C.p i ^ 2 * z i * ht i

/-- A full set of units in an integral group is automatically a Z-basis. -/
theorem dual (y : V → ℝ) : y ∈ C.units ↔ ∀ u, whole (pairing C.p (C.point u) y) := by
  constructor
  · exact fun hy u => C.integral _ (C.member u) _ hy
  · intro h
    unfold whole at h
    choose k hk using h
    have he : y = ∑ u, k u • C.point u := by
      funext i
      rw [Finset.sum_apply]
      have e := expand_of_matrix C.nz C.orthogonal (x := C.point) (fun _ _ => rfl) y i
      simpa only [hk,Pi.smul_apply,zsmul_eq_mul] using e.symm
    rw [he]
    exact C.units.sum_mem fun u _ => C.units.zsmul_mem (C.member u) (k u)

end RootCode
end A57.Order
end
