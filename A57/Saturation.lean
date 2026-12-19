import A57.Perp

/-!
# Saturating the arithmetic alphabet

In a system of oriented roots, form every root of each allowed square
inside the rational span. This complete pool has rational pairings.
Its integer span contains the original lattice, which is recovered
as the lift of a unique self-perpendicular subgroup.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Order
open Matrix Finset
open scoped Classical
variable {V : Type*} [Fintype V]

def SameSquare (x y : V → ℝ) : Prop := ∀ i, (x i)^2 = (y i)^2

theorem same_norm {x y : V → ℝ} (p : V → ℝ) (h : SameSquare x y) :
    pairing p x x = pairing p y y := by
  apply sum_congr rfl
  intro i _
  change (p i*x i)*(p i*x i) = (p i*y i)*(p i*y i)
  rw [← sq,← sq,mul_pow,mul_pow,h i]

namespace RootCode
variable [DecidableEq V] (C : RootCode V)

theorem span_iff (x : V → ℝ) :
    C.RationalSpan x ↔ ∀ u, rat (pairing C.p (C.point u) x) := by
  constructor
  · rintro ⟨a,ha⟩ u
    exact ⟨a u,C.unique_expansion ha u⟩
  · intro h
    unfold rat at h
    choose a ha using h
    refine ⟨a,fun i => ?_⟩
    simpa only [ha] using (expand_of_matrix C.nz C.orthogonal (x := C.point)
      (fun _ _ => rfl) x i).symm

theorem span_point (u : V) : C.RationalSpan (C.point u) := by
  apply (C.span_iff _).mpr
  intro v
  rw [C.pair_orthogonal]
  split
  · exact rat_one
  · exact rat_zero

theorem rat_pair {x y : V → ℝ} (hx : C.RationalSpan x) (hy : C.RationalSpan y) :
    rat (pairing C.p x y) := by
  obtain ⟨a,ha⟩ := hx
  have e : pairing C.p x y = ∑ u, (a u : ℝ)*pairing C.p (C.point u) y := by
    simp only [pairing,dotProduct,Pi.mul_apply,ha,Finset.mul_sum,Finset.sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [e]
  exact rat.sum fun u => rat.mul ⟨a u,rfl⟩ ((C.span_iff _).mp hy u)

/-- The only vectors of norm one in the lattice are the signed roots. -/
theorem norm_one {x : V → ℝ} (hx : x ∈ C.units) (hn : pairing C.p x x = 1) :
    ∃ u, x = C.point u ∨ x = -C.point u := by
  by_contra! h
  have hzero (u : V) : pairing C.p (C.point u) x = 0 := by
    apply unit_dot (C.unit u) hn (C.integral _ (C.member u) _ hx)
    · intro he
      apply (h u).1
      funext i
      exact mul_left_cancel₀ (C.nz i) (congrFun he.symm i)
    · intro he
      apply (h u).2
      funext i
      apply mul_left_cancel₀ (C.nz i)
      change C.p i*x i = C.p i * -C.point u i
      rw [mul_neg]
      have e : C.p i*C.point u i = -(C.p i*x i) := congrFun he i
      rw [e,neg_neg]
  have hz : x = 0 := by
    funext i
    have h := expand_of_matrix C.nz C.orthogonal (x := C.point) (fun _ _ => rfl) x i
    simpa [hzero] using h.symm
  rw [hz,pairing_zero] at hn
  exact zero_ne_one hn

theorem selfdual (x : V → ℝ) :
    x ∈ C.units ↔ ∀ y ∈ C.units, whole (pairing C.p x y) := by
  refine ⟨C.integral x,fun h => (C.dual x).mpr fun u => ?_⟩
  rw [pairing_comm]
  exact h _ (C.member u)

theorem units_le {G : AddSubgroup (V → ℝ)} (h : ∀ u, C.point u ∈ G) :
    C.units ≤ G := by
  intro x hx
  have hu := (C.dual _).mp hx
  unfold whole at hu
  choose k hk using hu
  have he : x = ∑ u, k u • C.point u := by
    funext i
    rw [Finset.sum_apply]
    simpa only [hk,Pi.smul_apply,zsmul_eq_mul] using (expand_of_matrix C.nz C.orthogonal
      (x := C.point) (fun _ _ => rfl) x i).symm
  rw [he]
  exact G.sum_mem fun u _ => G.zsmul_mem (h u) (k u)

def roots : Set (V → ℝ) :=
  {x | C.RationalSpan x ∧ ∃ u, SameSquare x (C.point u)}

omit [DecidableEq V] in
theorem finite_roots : C.roots.Finite := by
  let F (i : V) : Finset ℝ := univ.biUnion fun u => {C.point u i,-C.point u i}
  have hf : {x : V → ℝ | ∀ i, x i ∈ (↑(F i) : Set ℝ)}.Finite :=
    Set.Finite.pi' (fun i => (F i).finite_toSet)
  apply hf.subset
  rintro x ⟨_,u,hu⟩ i
  refine mem_biUnion.mpr ⟨u,mem_univ u,?_⟩
  simpa using (sq_eq_sq_iff_eq_or_eq_neg.mp (hu i))

def pool : Pool V where
  p := C.p
  nz := C.nz
  X := C.finite_roots.toFinset
  unit := by
    intro x hx
    obtain ⟨_,u,hu⟩ := C.finite_roots.mem_toFinset.mp hx
    exact (same_norm C.p hu).trans (C.unit u)
  rational := by
    intro x hx y hy
    exact C.rat_pair (C.finite_roots.mem_toFinset.mp hx).1 (C.finite_roots.mem_toFinset.mp hy).1

theorem in_pool (x : V → ℝ) : x ∈ C.pool.X ↔ C.RationalSpan x ∧ ∃ u, SameSquare x (C.point u) :=
  C.finite_roots.mem_toFinset

theorem member_pool (u : V) : C.point u ∈ C.pool.X :=
  (C.in_pool _).mpr ⟨C.span_point u,u,fun _ => rfl⟩

theorem le_R : C.units ≤ C.pool.R :=
  C.units_le (fun u => C.pool.root (C.member_pool u))

def subgroup : AddSubgroup C.pool.Group := C.pool.encode C.units

theorem subgroup_good : C.pool.SelfDual C.subgroup :=
  C.pool.selfdual_encode C.units C.le_R C.selfdual

theorem lift_eq : C.pool.lift C.subgroup = C.units :=
  C.pool.lift_encode C.units C.le_R C.selfdual

theorem dual_le_R {x : V → ℝ} (h : ∀ y ∈ C.pool.R, whole (pairing C.p x y)) :
    x ∈ C.pool.R :=
  C.le_R ((C.selfdual x).mpr fun y hy => h y (C.le_R hy))

end RootCode
end A57.Order
end
