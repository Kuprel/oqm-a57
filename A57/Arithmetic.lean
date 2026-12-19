import A57.Descent

/-!
# Arithmetic laws of the root construction

In split real coordinates we recover rational interpolation levels,
structure constants for multiplication in the basis of oriented roots,
the coordinates of the identity and of the trace weight. Thus this
Q-span is a unital reduced algebra. Closure and membership are tested
entirely on the root data.
-/

set_option autoImplicit false
noncomputable section
namespace A57.Order.RootCode
open Matrix Finset
open scoped Classical
variable {V : Type*} [Fintype V] (C : RootCode V)

/-- Membership in the rational span of the unit vectors. -/
def RationalSpan (x : V → ℝ) : Prop :=
  ∃ a : V → ℚ, ∀ i, x i = ∑ u, (a u : ℝ)*C.point u i

structure Arithmetic : Prop where
  levels : ∀ u, ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧ C.At u (t : ℝ)
  product : ∀ u v, C.RationalSpan (C.point u*C.point v)
  one : C.RationalSpan 1
  weight : C.RationalSpan (C.p*C.p)

variable [DecidableEq V] {C} {x y z : V → ℝ}

theorem rational_expansion (h : C.Keep z) (hx : C.Defined x) : C.RationalSpan x := by
  have rat_pair (u : V) : rat (pairing C.p (C.point u) x) := by
    have hsum : x = x*C.point C.a + x*C.missing*C.point C.b := by
      funext i
      rcases C.missing_at i with hh|hh
      · simp [hh.1,hh.2.1,hh.2.2]
      · simp [hh.1,hh.2]
    have hlin (a b : V → ℝ) :
        pairing C.p (C.point u) (a+b) = pairing C.p (C.point u) a + pairing C.p (C.point u) b := by
      rw [pairing,mul_add,dotProduct_add]
      rfl
    rw [hsum,hlin]
    exact (hx u C.a).add ((hx.mul (missing_defined h)) u C.b)
  unfold rat at rat_pair
  choose c hc using rat_pair
  refine ⟨c,fun i => ?_⟩
  simpa only [hc] using (expand_of_matrix C.nz C.orthogonal (x := C.point)
    (fun _ _ => rfl) x i).symm

theorem span_defined (h : C.Keep z) (hx : C.RationalSpan x) : C.Defined x := by
  obtain ⟨a,ha⟩ := hx
  have he : x = ∑ u, (a u : ℝ) • C.point u := by
    funext i
    simpa [Finset.sum_apply] using ha i
  intro i j
  rw [C.read_eq,he,map_sum,Matrix.sum_apply]
  refine rat.sum fun u => ?_
  rw [map_smul,Matrix.smul_apply,smul_eq_mul,← C.read_eq]
  exact rat.mul ⟨a u,rfl⟩ (point_defined h u i j)

theorem rational_products (h : C.Keep z) (hx : C.RationalSpan x) (hy : C.RationalSpan y) :
    C.RationalSpan (x*y) :=
  rational_expansion h ((span_defined h hx).mul (span_defined h hy))

theorem weight_identity (C : RootCode V) :
    (C.p*C.p) * (∑ u, C.point u*C.point u) = 1 := by
  funext i
  have he := congrArg (fun m : Matrix V V ℝ => m i i) C.orthogonal
  simp only [Matrix.mul_apply,transpose_apply,frame,of_apply,Matrix.one_apply,if_true] at he
  simp only [Finset.sum_apply,Pi.mul_apply,Pi.one_apply,Finset.mul_sum]
  rw [← he]
  exact sum_congr rfl fun u _ => by ring

theorem weight_defined (h : C.Keep z) : C.Defined (C.p*C.p) := by
  obtain ⟨F⟩ := C.choose_retraction _ h
  obtain ⟨y,hy⟩ := project_exists h F (C.p*C.p)
  let w := ∑ u, C.point u*C.point u
  have hw : C.Defined w := by
    intro i j
    unfold w
    rw [C.read_eq,map_sum,Matrix.sum_apply]
    refine rat.sum fun u => ?_
    rw [← C.read_eq]
    exact ((point_defined h u).mul (point_defined h u)) i j
  have hm := hy.mul hw
  have hid : C.p*C.p*w = 1 := C.weight_identity
  rw [hid] at hm
  have heq : y = C.p*C.p := by
    calc
      y = y * (C.p*C.p*w) := by rw [hid,mul_one]
      _ = C.p*C.p * (y*w) := mul_left_comm _ _ _
      _ = C.p*C.p := by rw [hm.eq C.defined_one,mul_one]
  rw [← heq]
  exact hy.defined

omit [DecidableEq V] in
theorem affine_diag {u : V} {t : ℝ} (h : C.At u t) (x : V → ℝ) :
    C.read x u u = (1-t)*C.read x C.a C.a + t*C.read x C.b C.b := by
  simp only [read,of_apply,pairing,dotProduct,Pi.mul_apply,Finset.mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by linear_combination C.p i^2*x i*h i

omit [DecidableEq V] in
theorem separates_ends (C : RootCode V) :
    let x := C.point C.b*C.point C.b - C.point C.a*C.point C.a
    0 < C.read x C.b C.b - C.read x C.a C.a := by
  intro x
  have hid : C.read x C.b C.b - C.read x C.a C.a = ∑ i, (C.p i*x i)^2 := by
    simp only [read,of_apply,pairing,dotProduct,Pi.mul_apply,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [x,Pi.sub_apply,Pi.mul_apply]
    ring
  rw [hid]
  obtain ⟨i,hi⟩ := C.varies
  have hn : x i ≠ 0 := by
    simp only [x,Pi.sub_apply,← sq]
    exact sub_ne_zero.mpr hi.symm
  exact sum_pos' (fun j _ => sq_nonneg _) ⟨i,mem_univ i,sq_pos_of_ne_zero (mul_ne_zero (C.nz i) hn)⟩

theorem rational_levels (h : C.Keep z) (u : V) :
    ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧ C.At u (t : ℝ) := by
  let x := C.point C.b*C.point C.b - C.point C.a*C.point C.a
  have hx : C.Defined x :=
    ((point_defined h C.b).mul (point_defined h C.b)).sub
      ((point_defined h C.a).mul (point_defined h C.a))
  obtain ⟨t,h0,h1,ht⟩ := C.interpolate u
  have he : t = (C.read x u u-C.read x C.a C.a)/(C.read x C.b C.b-C.read x C.a C.a) := by
    apply (eq_div_iff (ne_of_gt C.separates_ends)).mpr
    rw [affine_diag (show C.At u t from ht)]
    ring
  have hr : rat t := he.symm ▸ ((hx u u).sub (hx _ _)).div ((hx _ _).sub (hx _ _))
  obtain ⟨q,rfl⟩ := hr
  exact ⟨q,by exact_mod_cast h0,by exact_mod_cast h1,ht⟩

theorem arithmetic (h : C.Keep z) : C.Arithmetic :=
  ⟨rational_levels h,fun u v => rational_expansion h
    ((point_defined h u).mul (point_defined h v)),
    rational_expansion h C.defined_one,rational_expansion h (weight_defined h)⟩

/-- Coefficients of a rational relation cannot vanish after base change. -/
theorem unique_expansion (C : RootCode V) {a : V → ℚ}
    (hx : ∀ i, x i = ∑ u, (a u : ℝ)*C.point u i) (v : V) :
    pairing C.p (C.point v) x = (a v : ℝ) := by
  have e : pairing C.p (C.point v) x =
      ∑ u, (a u : ℝ)*pairing C.p (C.point v) (C.point u) := by
    simp only [pairing,dotProduct,Pi.mul_apply,hx,Finset.mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp [e,C.pair_orthogonal]

end A57.Order.RootCode
end
